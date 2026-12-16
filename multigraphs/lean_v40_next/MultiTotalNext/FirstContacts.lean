import MultiTotalNext.FirstSimple
import TotalColoring.Nonadjacent

/-!
# Large exterior neighborhoods

Adapt the arguments in v66 `Contacts`, `ContactMisses` and `Nonadjacent`
to a simple graph with a degree upper bound. The selected parts can now
include both tight and small parts, each with a separate contact bound.
We use the same constraint graph and ordered missing pairs as in v66.
-/

namespace MultiTotal.First

open Finset TotalColoring.Extraction TotalColoring.LargeCore
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} {w θ : ℝ} {X : Finset V} {T : Finset (Finset V)}

structure Contacts (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (w : ℝ)
    (X : Finset V) (T : Finset (Finset V)) : Prop where
  degrees : ∀ x, G.degree x ≤ d
  separate : (T : Set (Finset V)).PairwiseDisjoint id
  away : ∀ S ∈ T, Disjoint X S
  bound : ∀ S ∈ T, ∑ x ∈ X, degreeTo G S x ≤ 100 * w * d ^ 2
  sparse : ∀ U ⊆ X, U.card ≤ d → ∑ x ∈ U, degreeTo G U x ≤ (1 - 50 * w ^ 2) * d * U.card

namespace Contacts

variable {G} (h : Contacts G d w X T)

include h

theorem row (x : V) : ∑ S ∈ T, degreeTo G S x ≤ d := by
  let f (z : V) : ℝ := if G.Adj x z then 1 else 0
  have eq (S : Finset V) : degreeTo G S x = ∑ z ∈ S, f z := by
    unfold f
    rw [← sum_filter]
    simp [degreeTo]
  have total := row_le G h.degrees (covered T) x
  simp_rw [eq]
  rw [eq, covered, sum_biUnion h.separate] at total
  exact total

theorem heavy_low {x : V} (hx : Heavy G d θ T x) :
    degreeTo G X x ≤ (1 - θ) * d := by
  obtain ⟨S, hs, large⟩ := hx
  linarith only [large, rows_le G h.degrees (h.away S hs) x]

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
    · simpa only [add_zero] using row.trans (add_le_add (row_le G h.degrees X x) le_rfl)
  exact_mod_cast bound

theorem original (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (beta : w ^ 2 ≤ θ) (x : V)
    (high : (1 - w ^ 2 / 100) * d ≤ ((constraint G d θ X T).degree x : ℝ)) :
    (constraint G d θ X T).neighborFinset x ⊆ X.filter (G.Adj x) := by
  let J := constraint G d θ X T
  have sub := (h.neighbors hd ht pos tiny x).1
  have eq : X.filter (J.Adj x) = J.neighborFinset x := by
    ext y
    exact ⟨fun hy => (J.mem_neighborFinset x y).mpr (mem_filter.mp hy).2,
      fun hy => mem_filter.mpr ⟨sub hy, (J.mem_neighborFinset x y).mp hy⟩⟩
  have light : ¬ Heavy G d θ T x := by
    intro heavy
    have row : degreeTo J X x ≤ degreeTo G X x + θ * d / 100 := by
      simpa only [ite_eq_left heavy] using h.constraint_row hd ht pos tiny x (Subset.refl X)
    rw [degreeTo, eq, J.card_neighborFinset_eq_degree] at row
    unfold J at row
    have dp : (0 : ℝ) < d := by positivity
    linarith only [row, h.heavy_low heavy, mul_pos ht dp, mul_le_mul_of_nonneg_right beta dp.le, high]
  intro y hy
  refine mem_filter.mpr ⟨sub hy, ?_⟩
  rcases ((J.mem_neighborFinset x y).mp hy).2.2.2 with adj | ⟨S, hs, contact, _⟩
  · exact adj
  · exact (light ⟨S, hs, contact⟩).elim

theorem many (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (beta : w ^ 2 ≤ θ) (small : w ^ 2 ≤ 1)
    (large : 4 ≤ w ^ 2 * d)
    {Y : Finset V} (inside : Y ⊆ X) (cap : Y.card ≤ d)
    (high : (1 - w ^ 2 / 100) * d ≤ (Y.card : ℝ)) :
    w ^ 2 * d ^ 2 / 4 ≤ ((missingPairs (constraint G d θ X T) Y).card : ℝ) := by
  let J := constraint G d θ X T
  have dn : 0 ≤ (d : ℝ) := by positivity
  have pair (x : V) (hx : x ∈ Y) :
      ((Y.card : ℝ) - 1 - degreeTo G Y x) / 2 ≤ (Y.card : ℝ) - 1 - degreeTo J Y x := by
    have inc := h.constraint_row hd ht pos tiny x inside
    split at inc
    · rename_i heavy
      have low := (degreeTo_mono G inside x).trans (h.heavy_low heavy)
      unfold J
      linarith only [inc, low, high, large, mul_le_mul_of_nonneg_right beta dn]
    · unfold J
      linarith only [inc, row_nonneg G hx]
  have size : (d : ℝ) / 2 ≤ Y.card := by
    linarith only [high, mul_le_mul_of_nonneg_right small dn, dn]
  have surplus : w ^ 2 * d ≤ (Y.card : ℝ) - 1 - (1 - 50 * w ^ 2) * d := by
    linarith only [high, large]
  refine le_trans ?_ ((sum_le_sum pair).trans (missing_count J Y))
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have total := mul_le_mul size surplus (show (0 : ℝ) ≤ w ^ 2 * d by positivity)
    (Nat.cast_nonneg (α := ℝ) Y.card)
  linarith only [total, h.sparse Y inside cap]

theorem neighborhood (hd : 0 < d) (ht : 0 < θ) (pos : 0 ≤ w)
    (tiny : 100 * w ≤ θ ^ 3 / 100) (beta : w ^ 2 ≤ θ) (small : w ^ 2 ≤ 1)
    (large : 4 ≤ w ^ 2 * d) (x : V)
    (high : (1 - w ^ 2 / 100) * d ≤ ((constraint G d θ X T).degree x : ℝ)) :
    w ^ 2 * d ^ 2 / 4 ≤ ((missingPairs (constraint G d θ X T)
      ((constraint G d θ X T).neighborFinset x)).card : ℝ) := by
  obtain ⟨sub, cap⟩ := h.neighbors hd ht pos tiny x
  exact h.many hd ht pos tiny beta small large sub
    (by rwa [SimpleGraph.card_neighborFinset_eq_degree])
    (by rwa [SimpleGraph.card_neighborFinset_eq_degree])

end Contacts
end MultiTotal.First
