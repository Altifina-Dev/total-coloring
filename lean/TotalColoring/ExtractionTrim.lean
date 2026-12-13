import TotalColoring.ExtractionMirror

/-!
# Trimming the reflected cells

Delete the misplaced vertices and the vertices with too many neighbors
outside their cell, together with all their reflections. The remaining
cells are interchanged exactly by reflection. The cost in minimum degree
and in every large cut is controlled by one bound on the deletion size.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {d : ℕ} {a B b m : ℝ} {P : Finset (Finset V)}

def leaky (a : ℝ) (X : Finset V) : Finset V :=
  X.filter fun x => a < degreeTo G Xᶜ x

theorem leaky_charge (a : ℝ) (X : Finset V) :
    ((leaky G a X).card : ℝ) * a ≤ cut G X := by
  calc
    _ = ∑ _x ∈ leaky G a X, a := by simp
    _ ≤ ∑ x ∈ leaky G a X, degreeTo G Xᶜ x :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun x _ _ => degreeTo_nonneg G _ x

/-- This includes the first stage, where the old cut budget vanishes. -/
theorem Cells.leaky_bound (h : Cells G d B P) (ha : 0 ≤ a) (cost : B ≤ a ^ 2) :
    ((P.biUnion (leaky G a)).card : ℝ) ≤ 2 * a := by
  rcases ha.eq_or_lt with rfl | pos
  · have empty : P.biUnion (leaky G 0) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨X, hX, hx⟩ := mem_biUnion.mp hx
      have out : degreeTo G Xᶜ x ≤ cut G X :=
        single_le_sum (f := degreeTo G Xᶜ) (fun y _ => degreeTo_nonneg G _ y) (mem_filter.mp hx).1
      have high : 0 < degreeTo G Xᶜ x := (mem_filter.mp hx).2
      linarith only [out, high, h.boundary X hX, cost]
    simp [empty]
  · have count : ((P.biUnion (leaky G a)).card : ℝ) ≤
        ∑ X ∈ P, ((leaky G a X).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := P) (t := leaky G a))
    apply le_of_mul_le_mul_right _ pos
    calc
      _ ≤ (∑ X ∈ P, ((leaky G a X).card : ℝ)) * a :=
        mul_le_mul_of_nonneg_right count pos.le
      _ = ∑ X ∈ P, ((leaky G a X).card : ℝ) * a := sum_mul _ _ _
      _ ≤ ∑ X ∈ P, cut G X := sum_le_sum fun X _ => leaky_charge G a X
      _ ≤ _ := by linarith only [h.total, cost]

omit [Fintype V] in
/-- Deleting `D` loses at most one neighbor for each of its vertices. -/
theorem degreeTo_sdiff_le (X D : Finset V) (x : V) :
    degreeTo G X x ≤ degreeTo G (X \ D) x + D.card := by
  have sub : X ⊆ X \ D ∪ D := by
    intro y hy
    by_cases h : y ∈ D
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, h⟩)
  have bound := degreeTo_mono G sub x
  rw [degreeTo_union G sdiff_disjoint] at bound
  exact bound.trans (add_le_add_right (degreeTo_le_card G D x) _)

theorem cross_le_degree (cap : ∀ x, G.degree x ≤ d) (X Y : Finset V) :
    cross G X Y ≤ X.card * (d : ℝ) := by
  calc
    _ ≤ ∑ _x ∈ X, (d : ℝ) := sum_le_sum fun x _ => by
      have e := degreeTo_mono G (subset_univ Y) x
      rw [degreeTo_univ] at e
      exact e.trans (by exact_mod_cast cap x)
    _ = _ := by simp

/-- Reinsert the deleted vertices on one side of the partition. -/
theorem RobustCut.sdiff (cap : ∀ x, G.degree x ≤ d) {X : Finset V}
    (robust : RobustCut G d b X) (D : Finset V) :
    RobustCut G d (b - D.card * (d : ℝ)) (X \ D) := by
  intro S T eq dis bigS bigT
  let R := X ∩ D
  have all : S ∪ R ∪ T = X := by
    rw [union_right_comm, eq]
    ext x
    simp [R]
    tauto
  have apart : Disjoint (S ∪ R) T := by
    refine disjoint_left.mpr fun x hx ht => ?_
    rcases mem_union.mp hx with hs | hr
    · exact disjoint_left.mp dis hs ht
    · have h : x ∈ X \ D := eq ▸ mem_union_right S ht
      exact (mem_sdiff.mp h).2 (mem_inter.mp hr).2
  have inc : (S.card : ℝ) ≤ (S ∪ R).card := by exact_mod_cast card_le_card subset_union_left
  have many := robust (S ∪ R) T all apart (by linarith) bigT
  have size : (R.card : ℝ) ≤ D.card := by exact_mod_cast card_le_card inter_subset_right
  linarith only [many, cross_union_le G S R T, cross_le_degree G cap R T,
    mul_le_mul_of_nonneg_right size (show 0 ≤ (d : ℝ) by positivity)]

variable (f : V ≃ V) {p : Finset V → Finset V}

/-- Cells after deleting the same exceptional set on both sides. -/
structure Clean (P : Finset (Finset V)) (p : Finset V → Finset V) (D : Finset V)
    (d : ℕ) (m b : ℝ) : Prop where
  invariant : ∀ x, f x ∈ D ↔ x ∈ D
  reflects : ∀ X ∈ P, mirror f (X \ D) = p X \ D
  lower : ∀ X ∈ P, ∀ x ∈ X \ D, m ≤ degreeTo G (X \ D) x
  robust : ∀ X ∈ P, RobustCut G d b (X \ D)

omit [Fintype V] in
theorem Partners.misplaced_bound (h : Partners f d B P p)
    (hd : 0 < d) (ha : 0 ≤ a) (ad : a ≤ d) (cost : B ≤ a ^ 2) :
    ((misplaced f P p).card : ℝ) ≤ P.card ^ 2 * (6 * a) := by
  apply le_of_mul_le_mul_right _ (show 0 < (d : ℝ) by positivity)
  have cmp : 6 * B ≤ 6 * a * d := by
    linarith only [cost, mul_le_mul_of_nonneg_left ad ha]
  linarith only [h.total, mul_le_mul_of_nonneg_left cmp (sq_nonneg (P.card : ℝ))]

omit [Fintype V] in
theorem Partners.reflects (h : Partners f d B P p) (inv : Function.Involutive f)
    {D : Finset V} (stable : ∀ x, f x ∈ D ↔ x ∈ D) (sub : misplaced f P p ⊆ D)
    {X : Finset V} (hx : X ∈ P) : mirror f (X \ D) = p X \ D := by
  have goes {Y : Finset V} (hy : Y ∈ P) {x : V} (xin : x ∈ Y) (good : x ∉ D) :
      f x ∈ p Y := by
    by_contra absent
    exact good (sub (mem_biUnion.mpr ⟨Y, hy, mem_sdiff.mpr
      ⟨xin, fun hm => absent ((mem_mirror f inv).mp hm)⟩⟩))
  ext x
  rw [mem_mirror f inv, mem_sdiff, stable, mem_sdiff]
  constructor
  · rintro ⟨hin, hout⟩
    have e := goes hx hin (fun hm => hout ((stable x).mp hm))
    rw [inv x] at e
    exact ⟨e, hout⟩
  · rintro ⟨hin, hout⟩
    have e := goes (h.mem X hx) hin hout
    rw [h.involutive X hx] at e
    exact ⟨e, hout⟩

/-- Simultaneous trimming. The bound also holds when the old budget is zero. -/
theorem Cells.trim (h : Cells G d B P) (partners : Partners f d B P p)
    (inv : Function.Involutive f) (hd : 0 < d)
    (ha : 0 ≤ a) (ad : a ≤ d) (cost : B ≤ a ^ 2)
    (low : ∀ x, m ≤ G.degree x) (cap : ∀ x, G.degree x ≤ d)
    (robust : ∀ X ∈ P, RobustCut G d b X) :
    ∃ D : Finset V, (D.card : ℝ) ≤ (12 * P.card ^ 2 + 4) * a ∧
      Clean G f P p D d (m - a - D.card) (b - D.card * (d : ℝ)) := by
  let M := misplaced f P p
  let A := P.biUnion (leaky G a)
  let E := M ∪ A
  let D := E ∪ mirror f E
  have stable (x : V) : f x ∈ D ↔ x ∈ D := by
    simp only [D, mem_union, mem_mirror f inv, inv x, or_comm]
  have sub : M ⊆ D := fun _ hx => mem_union_left _ (mem_union_left _ hx)
  have size : (D.card : ℝ) ≤ (12 * P.card ^ 2 + 4) * a := by
    have dsize : (D.card : ℝ) ≤ E.card + ((mirror f E).card : ℝ) := by
      exact_mod_cast card_union_le E (mirror f E)
    rw [mirror, card_map] at dsize
    have esize : (E.card : ℝ) ≤ M.card + (A.card : ℝ) := by exact_mod_cast card_union_le M A
    have msize : (M.card : ℝ) ≤ P.card ^ 2 * (6 * a) :=
      partners.misplaced_bound f hd ha ad cost
    have asize : (A.card : ℝ) ≤ 2 * a := h.leaky_bound G ha cost
    linarith only [dsize, esize, msize, asize]
  refine ⟨D, size, stable, fun _ hx => partners.reflects f inv stable sub hx, ?_,
    fun X hx => (robust X hx).sdiff G cap D⟩
  intro X hx x good
  obtain ⟨xin, xout⟩ := mem_sdiff.mp good
  have out : degreeTo G Xᶜ x ≤ a := by
    apply le_of_not_gt
    intro high
    have leak : x ∈ A := mem_biUnion.mpr ⟨X, hx, mem_filter.mpr ⟨xin, high⟩⟩
    exact xout (mem_union_left _ (mem_union_right _ leak))
  linarith only [out, low x, degreeTo_compl G X x, degreeTo_sdiff_le G X D x]

omit [Fintype V] in
theorem Clean.weaken {D : Finset V} (h : Clean G f P p D d m b)
    {m' b' : ℝ} (hm : m' ≤ m) (hb : b' ≤ b) :
    Clean G f P p D d m' b' := by
  refine ⟨h.invariant, h.reflects, fun X hx x good => hm.trans (h.lower X hx x good), ?_⟩
  intro X hx S T eq dis bigS bigT
  exact hb.trans_lt (h.robust X hx S T eq dis bigS bigT)

end

end TotalColoring.Extraction
