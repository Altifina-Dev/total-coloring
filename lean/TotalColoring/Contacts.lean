import TotalColoring.Extracted

/-! Section 4, step 3. Add an edge between any two exterior vertices
with heavy contacts at the same tight part. The degree estimate uses
a sum of products of contact counts, avoiding any rounding of 1/θ. -/

namespace TotalColoring.Extraction

open Finset
open scoped Classical

variable {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {d : ℕ} {w θ : ℝ} {X : Finset V} {T : Finset (Finset V)}

/-- The contact counts are unnormalized. X is the exterior. -/
structure Contacts (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (w : ℝ)
    (X : Finset V) (T : Finset (Finset V)) : Prop where
  regular : G.IsRegularOfDegree d
  separate : (T : Set (Finset V)).PairwiseDisjoint id
  away : ∀ S ∈ T, Disjoint X S
  bound : ∀ S ∈ T, ∑ x ∈ X, degreeTo G S x ≤ 100 * w * d ^ 2
  sparse : ∀ U ⊆ X, U.card ≤ d → ∑ x ∈ U, degreeTo G U x ≤ (1 - 50 * w ^ 2) * d * U.card

/-- Vertices outside X are isolated. -/
def constraint (d : ℕ) (θ : ℝ) (X : Finset V) (T : Finset (Finset V)) : SimpleGraph V where
  Adj x y := x ∈ X ∧ y ∈ X ∧ x ≠ y ∧
    (G.Adj x y ∨ ∃ S ∈ T, θ * d < degreeTo G S x ∧ θ * d < degreeTo G S y)
  symm := by
    constructor
    rintro x y ⟨hx, hy, ne, adj | ⟨S, hs, lo, hi⟩⟩
    · exact ⟨hy, hx, ne.symm, .inl adj.symm⟩
    · exact ⟨hy, hx, ne.symm, .inr ⟨S, hs, hi, lo⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

def Heavy (d : ℕ) (θ : ℝ) (T : Finset (Finset V)) (x : V) :=
  ∃ S ∈ T, θ * d < degreeTo G S x

namespace Contacts

variable {G} (h : Contacts G d w X T)

include h

theorem row (x : V) : ∑ S ∈ T, degreeTo G S x ≤ d := by
  let f (z : V) : ℝ := if G.Adj x z then 1 else 0
  have eq (S : Finset V) : degreeTo G S x = ∑ z ∈ S, f z := by
    unfold f
    rw [← sum_filter]
    simp [degreeTo]
  have total := degreeTo_le G h.regular (covered T) x
  simp_rw [eq]
  rw [eq, covered, sum_biUnion h.separate] at total
  exact total

theorem heavy_low {x : V} (hx : Heavy G d θ T x) :
    degreeTo G X x ≤ (1 - θ) * d := by
  obtain ⟨S, hs, large⟩ := hx
  linarith only [large, degreeTo_add_le G h.regular (h.away S hs) x]

theorem extra (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (x : V)
    {Y : Finset V} (sub : Y ⊆ X)
    (new : ∀ y ∈ Y, (constraint G d θ X T).Adj x y ∧ ¬G.Adj x y) :
    (Y.card : ℝ) ≤ θ * d / 100 := by
  let f (S : Finset V) (y : V) := degreeTo G S x * degreeTo G S y
  have lower (y : V) (hy : y ∈ Y) : (θ * d) ^ 2 ≤ ∑ S ∈ T, f S y := by
    obtain ⟨edge, missed⟩ := new y hy
    obtain ⟨S, hs, left, right⟩ := edge.2.2.2.resolve_left missed
    rw [sq]
    exact (mul_le_mul left.le right.le (by positivity) (degreeTo_nonneg G S x)).trans
      (single_le_sum (f := fun S => f S y) (fun U _ =>
        mul_nonneg (degreeTo_nonneg G U x) (degreeTo_nonneg G U y)) hs)
  have upper (S : Finset V) (hs : S ∈ T) :
      ∑ y ∈ Y, f S y ≤ degreeTo G S x * (100 * w * d ^ 2) := by
    unfold f
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub
      (fun y _ _ => degreeTo_nonneg G S y)).trans (h.bound S hs)) (degreeTo_nonneg G S x)
  have low := sum_le_sum lower
  rw [sum_const, nsmul_eq_mul, sum_comm] at low
  have high := sum_le_sum upper
  rw [← sum_mul] at high
  have cap := (low.trans high).trans (mul_le_mul_of_nonneg_right (h.row x) (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < (θ * d) ^ 2 by positivity)
  linarith only [cap, mul_le_mul_of_nonneg_right tiny (show 0 ≤ (d : ℝ) ^ 3 by positivity)]

theorem constraint_row (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (x : V) {U : Finset V} (sub : U ⊆ X) :
    degreeTo (constraint G d θ X T) U x ≤ degreeTo G U x +
      (if Heavy G d θ T x then θ * d / 100 else 0) := by
  let J := constraint G d θ X T
  let Y := U.filter fun y => J.Adj x y ∧ ¬ G.Adj x y
  have incl : U.filter (J.Adj x) ⊆ U.filter (G.Adj x) ∪ Y := by
    intro y hy
    obtain ⟨u, adj⟩ := mem_filter.mp hy
    by_cases old : G.Adj x y
    · exact mem_union_left _ (mem_filter.mpr ⟨u, old⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨u, adj, old⟩)
  have count : degreeTo J U x ≤ degreeTo G U x + Y.card := by
    unfold degreeTo
    exact_mod_cast (card_le_card incl).trans (card_union_le _ _)
  refine count.trans (add_le_add le_rfl ?_)
  split
  · exact h.extra hd ht pos tiny x ((filter_subset _ _).trans sub) (fun _ hy => (mem_filter.mp hy).2)
  · rename_i light
    have empty : Y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨_, edge, missed⟩ := mem_filter.mp hy
      obtain ⟨S, hs, large, _⟩ := edge.2.2.2.resolve_left missed
      exact light ⟨S, hs, large⟩
    simp [empty]

theorem neighbors (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (x : V) :
    (constraint G d θ X T).neighborFinset x ⊆ X ∧
    (constraint G d θ X T).degree x ≤ d := by
  let J := constraint G d θ X T
  have sub : J.neighborFinset x ⊆ X := fun y hy => (J.mem_neighborFinset x y |>.mp hy).2.1
  have eq : degreeTo J X x = J.degree x := by
    have same : X.filter (J.Adj x) = J.neighborFinset x := by
      ext y
      exact ⟨fun hy => (J.mem_neighborFinset x y).mpr (mem_filter.mp hy).2,
        fun hy => mem_filter.mpr ⟨sub hy, (J.mem_neighborFinset x y).mp hy⟩⟩
    rw [degreeTo, same, J.card_neighborFinset_eq_degree]
  refine ⟨sub, ?_⟩
  have row := h.constraint_row hd ht pos tiny x (Subset.refl X)
  rw [eq] at row
  have bound : (J.degree x : ℝ) ≤ d := by
    split at row
    · rename_i heavy
      linarith only [row, h.heavy_low heavy, mul_pos ht (show (0 : ℝ) < d by positivity)]
    · simpa only [add_zero] using row.trans (add_le_add (degreeTo_le G h.regular X x) le_rfl)
  exact_mod_cast bound

end Contacts

end TotalColoring.Extraction
