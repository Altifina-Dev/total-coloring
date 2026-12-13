import TotalColoring.ExtractionWalks

/-!
# Walks in projected cores

The retained graph has the core itself as its vertex type. Its two parts
are equal in an ordinary core, and disjoint in a bipartite core. In both
cases the same projection counts walks from the first part to the second.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {L r : ℝ} {d t : ℕ} {σ : ℕ → ℝ}

def forget : V ⊕ V → V := Sum.elim id id

omit [Fintype V] [DecidableRel G.Adj] in
theorem forget_inj (x y z : V ⊕ V) (hy : G.bipartiteDoubleCover.Adj x y)
    (hz : G.bipartiteDoubleCover.Adj x z) (eq : forget y = forget z) : y = z := by
  cases x <;> cases y <;> cases z <;> simp [bipartiteDoubleCover, forget] at * <;> assumption

omit [Fintype V] [DecidableRel G.Adj] in
theorem side_flip (x y : V ⊕ V) (h : G.bipartiteDoubleCover.Adj x y) :
    x.isLeft = !y.isLeft := by
  cases x <;> cases y <;> simp [bipartiteDoubleCover] at *

namespace CleanCover

variable (C : CleanCover G d L r σ t) {X : Finset (V ⊕ V)}

/-- The retained graph contains exactly the original edges across the
two parts. When the parts agree it is the entire induced graph. -/
def retainedGraph (X : Finset (V ⊕ V)) : SimpleGraph (C.core X) where
  Adj u v := G.Adj u.val v.val ∧
    ((u.val ∈ C.part X ∧ v.val ∈ C.part (C.p X)) ∨
      (v.val ∈ C.part X ∧ u.val ∈ C.part (C.p X)))
  symm := by
    constructor
    rintro u v ⟨adj, sep⟩
    exact ⟨adj.symm, sep.symm⟩
  loopless := ⟨by intro u; simp⟩

theorem projection (hx : X ∈ C.P) (anchor : C.core X) :
    ∃ π : V ⊕ V → C.core X,
      Projection G.bipartiteDoubleCover (kept X C.D) (C.retainedGraph X) π ∧
      ∀ y ∈ kept X C.D, (π y).val = forget y := by
  have inside (y : V ⊕ V) (hy : y ∈ kept X C.D) : forget y ∈ C.core X := by
    cases y with
    | inl v => exact mem_union_left _ (mem_plus.mpr hy)
    | inr v =>
      have hv : v ∈ C.part (C.p X) := by rw [C.opposite hx, mem_minus]; exact hy
      exact mem_union_right _ hv
  let π := fun y : V ⊕ V => if hy : y ∈ kept X C.D then
    (⟨forget y, inside y hy⟩ : C.core X) else anchor
  have val (y : V ⊕ V) (hy : y ∈ kept X C.D) : (π y).val = forget y := by simp [π, hy]
  refine ⟨π, ⟨?_, ?_⟩, val⟩
  · intro y hy z hz adj
    change G.Adj (π y).val (π z).val ∧ _
    rw [val y hy, val z hz, C.opposite hx]
    simp only [part, mem_plus, mem_minus]
    cases y <;> cases z <;> simp [bipartiteDoubleCover, forget] at adj ⊢ <;> tauto
  · intro x y z hy hz xy xz eq
    exact forget_inj x y z xy xz ((val y hy).symm.trans ((congrArg Subtype.val eq).trans (val z hz)))

theorem cell_order (order : (Fintype.card V : ℝ) ≤ L * d) (X : Finset (V ⊕ V)) :
    ((kept X C.D).card : ℝ) ≤ 2 * L * d := by
  have cap : ((kept X C.D).card : ℝ) ≤ Fintype.card (V ⊕ V) := by
    exact_mod_cast card_le_univ _
  rw [Fintype.card_sum, Nat.cast_add] at cap
  linarith only [cap, order]

theorem walk_cell (hd : 0 < d) (hl : 1 ≤ L) (hs : 0 < σ t) (high : σ t ≤ 1 / 10)
    (small : errorAt L r σ t ≤ 1 / 10) (order : (Fintype.card V : ℝ) ≤ L * d)
    (cap : ∀ x, G.degree x ≤ d) (hx : X ∈ C.P) :
    WalkCell G.bipartiteDoubleCover (kept X C.D) d (σ t) (σ t * d / (200 * L)) := by
  have lp : 0 < L := by linarith
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨hd, hs, high, by positivity, ?_, ?_, ?_, ?_, (C.clean.survivors hx).2.2⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hd', mul_le_mul_of_nonneg_right high hd'.le,
      mul_le_mul_of_nonneg_right hl hd'.le]
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (C.cell_order order X)
      (show 0 ≤ σ t * d by positivity)]
  · intro x
    rw [double_degree]
    exact cap _
  · intro x h
    apply le_trans _ ((C.clean.survivors hx).2.1 x h)
    exact mul_le_mul_of_nonneg_right (by linarith) hd'.le

/-- Size of an ordinary core, or the larger part size for a bipartite core. -/
def size (X : Finset (V ⊕ V)) := max (C.part X).card (C.part (C.p X)).card

theorem size_le (order : (Fintype.card V : ℝ) ≤ L * d) (X : Finset (V ⊕ V)) :
    (C.size X : ℝ) ≤ L * d := by
  have upper : C.size X ≤ Fintype.card V := max_le (card_le_univ _) (card_le_univ _)
  exact le_trans (by exact_mod_cast upper) order

/-- Every sufficient odd length works in every core at the same stage.
The first and second parts can coincide, including the two chosen ends. -/
theorem walks (hd : 0 < d) (hl : 1 ≤ L) (hs : 0 < σ t) (high : σ t ≤ 1 / 10)
    (small : errorAt L r σ t ≤ 1 / 10) (order : (Fintype.card V : ℝ) ≤ L * d)
    (cap : ∀ x, G.degree x ≤ d) (hx : X ∈ C.P)
    {ℓ : ℕ} (odd : Odd ℓ) (long : 16 * L / σ t + 3 ≤ ℓ)
    (u v : C.core X) (hu : u.val ∈ C.part X) (hv : v.val ∈ C.part (C.p X)) :
    (σ t / (200 * L ^ 2)) ^ (ℓ - 1) * (C.size X : ℝ) ^ (ℓ - 1) ≤
      (((C.retainedGraph X).finsetWalkLength ℓ u v).card : ℝ) := by
  obtain ⟨k, rfl⟩ := odd
  have lp : 0 < L := by linarith
  have time : ((kept X C.D).card : ℝ) ≤ k * (σ t * d / 4) := by
    have le : 16 * L / σ t ≤ 2 * (k : ℝ) := by push_cast at long; linarith
    have wide := (div_le_iff₀ hs).mp le
    linarith only [C.cell_order order X, mul_le_mul_of_nonneg_right wide
      (show 0 ≤ (d : ℝ) by positivity)]
  obtain ⟨π, proj, val⟩ := C.projection hx u
  have left : Sum.inl u.val ∈ kept X C.D := mem_plus.mp hu
  rw [C.opposite hx, mem_minus] at hv
  have right : Sum.inr v.val ∈ kept X C.D := hv
  have lower := (C.walk_cell hd hl hs high small order cap hx).walks proj
    Sum.isLeft (side_flip (G := G)) k time left right (by simp)
  have eu : π (.inl u.val) = u := Subtype.ext (val _ left)
  have ev : π (.inr v.val) = v := Subtype.ext (val _ right)
  rw [eu, ev] at lower
  rw [Nat.add_sub_cancel, ← mul_pow]
  apply le_trans _ lower
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (C.size_le order X)
    (show 0 ≤ σ t * L by positivity)]

/-- The projected degree estimate counts only edges retained in this core. -/
theorem retained_degree (hx : X ∈ C.P) (u : C.core X) :
    (1 - errorAt L r σ t) * d ≤ (C.retainedGraph X).degree u := by
  let J := C.retainedGraph X
  have bound (T : Finset V) (sub : T ⊆ C.core X)
      (edge : ∀ v : C.core X, v.val ∈ T → G.Adj u.val v.val → J.Adj u v) :
      degreeTo G T u.val ≤ J.degree u := by
    have incl : T.filter (G.Adj u.val) ⊆
        (J.neighborFinset u).map (.subtype fun z => z ∈ C.core X) := by
      intro v hv
      obtain ⟨vin, adj⟩ := mem_filter.mp hv
      exact mem_map.mpr ⟨⟨v, sub vin⟩, (J.mem_neighborFinset _ _).mpr (edge _ vin adj), rfl⟩
    have le := card_le_card incl
    rw [card_map, card_neighborFinset_eq_degree] at le
    unfold degreeTo
    exact_mod_cast le
  rcases mem_union.mp u.property with first | second
  · exact (C.retained hx first).trans (bound _ subset_union_right
      fun _ hv adj => ⟨adj, Or.inl ⟨first, hv⟩⟩)
  · have low := C.retained (C.partners.mem X hx) second
    rw [C.partners.involutive X hx] at low
    exact low.trans (bound _ subset_union_left fun _ hv adj => ⟨adj, Or.inr ⟨hv, second⟩⟩)

end CleanCover

end

end TotalColoring.Extraction
