import TotalColoring.ExtractionDouble

/-!
# Pairing cells under reflection

For an involution preserving adjacency, the reflected cells give a second
partition with the same boundary bounds. Each cell has exactly one large
intersection with a reflected cell. The small intersections together account
for few vertices. In the bipartite double cover the involution swaps copies.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cross_nonneg (S T : Finset V) : 0 ≤ cross G S T :=
  sum_nonneg fun x _ => degreeTo_nonneg G _ x

theorem cross_union_le (S T U : Finset V) :
    cross G (S ∪ T) U ≤ cross G S U + cross G T U := by
  have eq : cross G (S ∪ T) U + cross G (S ∩ T) U = cross G S U + cross G T U :=
    by unfold cross; exact sum_union_inter
  linarith only [eq, cross_nonneg G (S ∩ T) U]

variable [Fintype V]

theorem cut_inter_le (X Y : Finset V) : cut G (X ∩ Y) ≤ cut G X + cut G Y := by
  have comp : (X ∩ Y)ᶜ = Xᶜ ∪ Yᶜ := by ext; simp
  rw [cut, comp, cross_comm]
  apply le_trans (cross_union_le G _ _ _)
  rw [cross_comm G Xᶜ, cross_comm G Yᶜ]
  exact add_le_add (cross_mono G inter_subset_left (Subset.refl _))
    (cross_mono G inter_subset_right (Subset.refl _))

/-- The cut inside a larger set counts only edges of the full boundary. -/
theorem cross_sdiff_le_cut (X S : Finset V) : cross G S (X \ S) ≤ cut G S :=
  cross_mono G (Subset.refl _) fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2

variable (f : V ≃ V)

def mirror (X : Finset V) : Finset V := X.map f.toEmbedding

omit [Fintype V] in
theorem mem_mirror (inv : Function.Involutive f) {x : V} {X : Finset V} :
    x ∈ mirror f X ↔ f x ∈ X := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact (inv y).symm ▸ hy
  · intro hx
    exact mem_map.mpr ⟨f x, hx, inv x⟩

omit [Fintype V] in
theorem mirror_overlap (inv : Function.Involutive f) (X Y : Finset V) :
    (X ∩ mirror f Y).card = (Y ∩ mirror f X).card := by
  have eq : mirror f (X ∩ mirror f Y) = Y ∩ mirror f X := by
    ext x
    simp only [mem_mirror f inv, mem_inter, inv x, and_comm]
  rw [← eq]
  exact (card_map _).symm

theorem cut_mirror (inv : Function.Involutive f)
    (adj : ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y) (X : Finset V) :
    cut G (mirror f X) = cut G X := by
  have comp : (mirror f X)ᶜ = mirror f Xᶜ := by
    ext x
    simp only [mem_mirror f inv, mem_compl]
  rw [cut, comp, cut]
  unfold cross mirror
  rw [sum_map]
  apply sum_congr rfl
  intro x _
  have row : ((Xᶜ).map f.toEmbedding).filter (G.Adj (f x)) =
      (Xᶜ.filter (G.Adj x)).map f.toEmbedding := by
    rw [filter_map]
    congr 1
    ext y
    simp only [mem_filter, Function.comp_apply, Equiv.toEmbedding_apply, adj]
  unfold degreeTo
  rw [Equiv.toEmbedding_apply, row, card_map]

omit [DecidableRel G.Adj] [Fintype V] in
/-- Reflection of the two copies preserves the graph. -/
theorem swap_adj (x y : V ⊕ V) :
    G.bipartiteDoubleCover.Adj ((Equiv.sumComm V V) x) ((Equiv.sumComm V V) y) ↔
      G.bipartiteDoubleCover.Adj x y := by
  cases x <;> cases y <;> rfl

variable {d : ℕ} {B b : ℝ} {P : Finset (Finset V)}

/-- Large means that the overlap contains more than half the degree in vertices. -/
def Major (d : ℕ) (X Y : Finset V) : Prop :=
  (d : ℝ) < 2 * (X ∩ mirror f Y).card

omit [Fintype V] in
theorem Major.symm (inv : Function.Involutive f) {X Y : Finset V} (h : Major f d X Y) :
    Major f d Y X := by
  rw [Major, mirror_overlap f inv Y X]
  exact h

theorem Cells.overlap_cut (h : Cells G d B P) (inv : Function.Involutive f)
    (adj : ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y)
    {X Y : Finset V} (hx : X ∈ P) (hy : Y ∈ P) :
    cut G (X ∩ mirror f Y) ≤ 2 * B := by
  apply le_trans (cut_inter_le G _ _)
  rw [cut_mirror G f inv adj, two_mul]
  exact add_le_add (h.boundary _ hx) (h.boundary _ hy)

theorem Cells.unique_major (h : Cells G d B P) (inv : Function.Involutive f)
    (adj : ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y) (gap : 2 * B ≤ b)
    {X Y Z : Finset V} (hx : X ∈ P) (hy : Y ∈ P) (hz : Z ∈ P)
    (robust : RobustCut G d b X) (my : Major f d X Y) (mz : Major f d X Z) : Y = Z := by
  by_contra neq
  let S := X ∩ mirror f Y
  have sub : X ∩ mirror f Z ⊆ X \ S := by
    intro x hmem
    obtain ⟨inX, inZ⟩ := mem_inter.mp hmem
    refine mem_sdiff.mpr ⟨inX, fun hs => ?_⟩
    exact disjoint_left.mp (h.disjoint hy hz neq)
      ((mem_mirror f inv).mp (mem_inter.mp hs).2) ((mem_mirror f inv).mp inZ)
  have size : ((X ∩ mirror f Z).card : ℝ) ≤ (X \ S).card := by
    exact_mod_cast card_le_card sub
  have sy : (d : ℝ) < 2 * S.card := my
  unfold Major at mz
  have big := robust S (X \ S) (union_sdiff_of_subset inter_subset_left)
    sdiff_disjoint.symm (by linarith) (by linarith)
  exact (not_le_of_gt big) ((cross_sdiff_le_cut G X S).trans
    ((h.overlap_cut G f inv adj hx hy).trans gap))

omit [Fintype V] in
theorem cover_weight {ι : Type} (R : Finset ι) (A : ι → Finset V) {U : Finset V}
    (cover : ∀ x ∈ U, ∃ i ∈ R, x ∈ A i)
    (bound : ∀ i ∈ R, ((A i).card : ℝ) * d ≤ B) :
    (U.card : ℝ) * d ≤ R.card * B := by
  have sub : U ⊆ R.biUnion A := fun x hx => mem_biUnion.mpr (cover x hx)
  have size : (U.card : ℝ) ≤ ∑ i ∈ R, ((A i).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ (∑ i ∈ R, ((A i).card : ℝ)) * d :=
      mul_le_mul_of_nonneg_right size (by positivity)
    _ = ∑ i ∈ R, ((A i).card : ℝ) * d := sum_mul _ _ _
    _ ≤ ∑ _i ∈ R, B := sum_le_sum bound
    _ = _ := by simp

/-- All but the major intersection contribute at most `6B/d` vertices apiece. -/
theorem Cells.minor (h : Cells G d B P) (inv : Function.Involutive f)
    (adj : ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y)
    (low : ∀ x, 19 / 20 * (d : ℝ) ≤ G.degree x)
    {X Y : Finset V} (hx : X ∈ P) (hy : Y ∈ P) (minor : ¬ Major f d X Y) :
    ((X ∩ mirror f Y).card : ℝ) * d ≤ 6 * B := by
  have size := small_cut_order G low (S := X ∩ mirror f Y) (le_of_not_gt minor)
  linarith only [size, h.overlap_cut G f inv adj hx hy]

theorem Cells.exists_major (h : Cells G d B P) (inv : Function.Involutive f)
    (adj : ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y)
    (low : ∀ x, 19 / 20 * (d : ℝ) ≤ G.degree x)
    (small : 18 * P.card * B < (d : ℝ) ^ 2)
    {X : Finset V} (hx : X ∈ P) : ∃ Y ∈ P, Major f d X Y := by
  by_contra! minor
  have cover (x : V) (xX : x ∈ X) : ∃ Y ∈ P, x ∈ X ∩ mirror f Y := by
    obtain ⟨Y, hy, hv⟩ := h.cover (f x)
    exact ⟨Y, hy, mem_inter.mpr ⟨xX, (mem_mirror f inv).mpr hv⟩⟩
  have lim := cover_weight P (fun Y => X ∩ mirror f Y) cover
    (fun Y hy => h.minor G f inv adj low hx hy (minor Y hy))
  linarith only [lim, small, mul_le_mul_of_nonneg_right (h.size X hx)
    (show 0 ≤ (d : ℝ) by positivity)]

/-- A vertex is misplaced if its reflection lies outside its cell's partner. -/
def misplaced (P : Finset (Finset V)) (p : Finset V → Finset V) : Finset V :=
  P.biUnion fun X => X \ mirror f (p X)

structure Partners (d : ℕ) (B : ℝ) (P : Finset (Finset V)) (p : Finset V → Finset V) : Prop where
  mem : ∀ X ∈ P, p X ∈ P
  major : ∀ X ∈ P, Major f d X (p X)
  involutive : ∀ X ∈ P, p (p X) = X
  perCell : ∀ X ∈ P, ((X \ mirror f (p X)).card : ℝ) * d ≤ P.card * (6 * B)
  total : ((misplaced f P p).card : ℝ) * d ≤ P.card ^ 2 * (6 * B)

theorem Cells.partners (h : Cells G d B P) (inv : Function.Involutive f)
    (adj : ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y)
    (low : ∀ x, 19 / 20 * (d : ℝ) ≤ G.degree x)
    (gap : 2 * B ≤ b) (small : 18 * P.card * B < (d : ℝ) ^ 2)
    (robust : ∀ X ∈ P, RobustCut G d b X) :
    ∃ p : Finset V → Finset V, Partners f d B P p := by
  have existsPartner (X : Finset V) (hx : X ∈ P) := h.exists_major G f inv adj low small hx
  let p := fun X : Finset V => if hx : X ∈ P then (existsPartner X hx).choose else ∅
  have spec (X : Finset V) (hx : X ∈ P) : p X ∈ P ∧ Major f d X (p X) := by
    simpa [p, hx] using (existsPartner X hx).choose_spec
  have invol (X : Finset V) (hx : X ∈ P) : p (p X) = X := by
    obtain ⟨hy, hxy⟩ := spec X hx
    obtain ⟨hz, hyz⟩ := spec (p X) hy
    exact h.unique_major G f inv adj gap hy hz hx (robust _ hy) hyz (hxy.symm f inv)
  have bound (X : Finset V) (hx : X ∈ P) :
      ((X \ mirror f (p X)).card : ℝ) * d ≤ P.card * (6 * B) := by
    let R := P.erase (p X)
    have cover (x : V) (hmem : x ∈ X \ mirror f (p X)) : ∃ Y ∈ R, x ∈ X ∩ mirror f Y := by
      obtain ⟨xin, xout⟩ := mem_sdiff.mp hmem
      obtain ⟨Y, hy, hv⟩ := h.cover (f x)
      have uniq : Y ≠ p X := by
        rintro rfl
        exact xout ((mem_mirror f inv).mpr hv)
      exact ⟨Y, mem_erase.mpr ⟨uniq, hy⟩, mem_inter.mpr ⟨xin, (mem_mirror f inv).mpr hv⟩⟩
    have piece (Y : Finset V) (hy : Y ∈ R) : ((X ∩ mirror f Y).card : ℝ) * d ≤ 6 * B := by
      obtain ⟨neq, mem⟩ := mem_erase.mp hy
      apply h.minor G f inv adj low hx mem
      intro my
      exact neq (h.unique_major G f inv adj gap hx mem (spec X hx).1 (robust X hx) my (spec X hx).2)
    apply le_trans (cover_weight R (fun Y => X ∩ mirror f Y) cover piece)
    have nonneg := (cut_nonneg G X).trans (h.boundary X hx)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le) (by positivity)
  refine ⟨p, fun X hx => (spec X hx).1, fun X hx => (spec X hx).2, invol, bound, ?_⟩
  have cover (x : V) (hx : x ∈ misplaced f P p) := mem_biUnion.mp hx
  have total := cover_weight P (fun X => X \ mirror f (p X)) cover bound
  linarith only [total]

/-- The hierarchy of cut thresholds makes the old budget small compared
with the next threshold and with the reciprocal number of cells. -/
theorem CutScales.margins {σ : ℕ → ℝ} {K t : ℕ} (h : CutScales σ K)
    (ht : 1 ≤ t) (hk : t ≤ K) (small : 24 * t * σ (t - 1) < 1)
    (hd : 0 < d) :
    2 * (spent σ t * d ^ 2) ≤ σ t * d ^ 2 ∧
      18 * t * (spent σ t * d ^ 2) < (d : ℝ) ^ 2 := by
  have sp := h.spent_le ht (by omega)
  have a : 2 * spent σ t ≤ σ t := by linarith only [sp, h.step t ht hk, h.positive t ht hk]
  have c : 18 * t * spent σ t < 1 := by
    linarith only [small, mul_le_mul_of_nonneg_left sp (show 0 ≤ (t : ℝ) by positivity)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (d : ℝ))]
  · linarith only [mul_lt_mul_of_pos_right c (show 0 < (d : ℝ) ^ 2 by positivity)]

/-- Applying the mirror argument to the partition of the actual double cover. -/
theorem dense_mirror_partition [Nonempty V] {L r : ℝ}
    (hd : 0 < d) (hl : 1 ≤ L) (hr : 0 < r)
    (small : L * r ≤ 1 / 40) (cap : ∀ x, G.degree x ≤ d)
    (order : (Fintype.card V : ℝ) ≤ L * d)
    (dense : (1 - r ^ 2) * d * Fintype.card V ≤ 2 * (G.edgeFinset.card : ℝ))
    {σ : ℕ → ℝ} {K : ℕ} (scales : CutScales σ K) (limit : 6 * L < K + 1)
    (tiny : ∀ t, 1 ≤ t → t ≤ K → 24 * t * σ (t - 1) < 1) :
    ∃ S : Finset V, Trimmed G d L r S ∧
      ∃ (t : ℕ) (P : Finset (Finset (S ⊕ S))), 1 ≤ t ∧ t ≤ K ∧ P.card = t ∧
        Cells (G.induce (S : Set V)).bipartiteDoubleCover d (spent σ t * d ^ 2) P ∧
        (∀ X ∈ P, RobustCut (G.induce (S : Set V)).bipartiteDoubleCover d (σ t * d ^ 2) X) ∧
        ∃ p, Partners (Equiv.sumComm S S) d (spent σ t * d ^ 2) P p := by
  obtain ⟨S, trim, t, Q, ht, hk, nc, cells, robust⟩ :=
    dense_double_partition G hd hl hr small cap order dense scales limit
  refine ⟨S, trim, t, Q, ht, hk, nc, cells, robust, ?_⟩
  let H := G.induce (S : Set V)
  have low (x : S ⊕ S) : 19 / 20 * (d : ℝ) ≤ H.bipartiteDoubleCover.degree x := by
    rw [double_degree]
    apply le_trans _ (trim.lower _)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have inv : Function.Involutive (Equiv.sumComm S S) := by rintro (x | x) <;> rfl
  obtain ⟨gap, period⟩ := scales.margins ht hk (tiny t ht hk) hd
  exact cells.partners _ _ inv (swap_adj H) low gap (by rw [nc]; exact period) robust

end

end TotalColoring.Extraction
