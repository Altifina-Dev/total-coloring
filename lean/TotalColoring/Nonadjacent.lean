import TotalColoring.Contacts
import TotalColoring.SlotsLargeWalks

/-! Section 4, step 3. Dense neighborhoods in the constraint graph
retain many ordered nonadjacent pairs from the original graph. -/

namespace TotalColoring.Extraction

open Finset LargeCore
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {w θ : ℝ} {X : Finset V} {T : Finset (Finset V)}

omit [Fintype V] in
theorem row_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {Y : Finset V} {x : V} (hx : x ∈ Y) :
    0 ≤ (Y.card : ℝ) - 1 - degreeTo G Y x := by
  have sub : Y.filter (G.Adj x) ⊆ Y.erase x := by
    intro z hz
    obtain ⟨hy, h⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨h.ne.symm, hy⟩
  have le : (Y.filter (G.Adj x)).card + 1 ≤ Y.card :=
    (Nat.add_le_add_right (card_le_card sub) 1).trans_eq (card_erase_add_one hx)
  have bound : degreeTo G Y x + 1 ≤ Y.card := by unfold degreeTo; exact_mod_cast le
  linarith only [bound]

omit [Fintype V] in
theorem missing_count (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) :
    (∑ x ∈ Y, ((Y.card : ℝ) - 1 - degreeTo G Y x)) ≤ (missingPairs G Y).card := by
  have row (x : V) :
      (Y.card : ℝ) - 1 - degreeTo G Y x ≤ (Y.filter fun y => x ≠ y ∧ ¬G.Adj x y).card := by
    let B := Y.filter fun y => x ≠ y ∧ ¬G.Adj x y
    have sub : Y ⊆ insert x (Y.filter (G.Adj x) ∪ B) := by
      intro y hy
      by_cases same : y = x
      · exact mem_insert.mpr (.inl same)
      refine mem_insert.mpr (.inr ?_)
      by_cases adj : G.Adj x y
      · exact mem_union_left _ (mem_filter.mpr ⟨hy, adj⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hy, Ne.symm same, adj⟩)
    have le := (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) 1))
    have cast : (Y.card : ℝ) ≤ degreeTo G Y x + B.card + 1 := by unfold degreeTo; exact_mod_cast le
    change _ ≤ (B.card : ℝ)
    linarith only [cast]
  have sum : ∑ x ∈ Y, (Y.filter fun y => x ≠ y ∧ ¬ G.Adj x y).card = (missingPairs G Y).card := by
    simp only [missingPairs, card_filter, sum_product]
  rw [← sum, Nat.cast_sum]
  exact sum_le_sum fun x _ => row x

namespace Contacts

variable (h : Contacts G d w X T)

include h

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

end TotalColoring.Extraction
