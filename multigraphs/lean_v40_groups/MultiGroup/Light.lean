import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A class assignment for a part of a small core. Each original
vertex carries its full number of boundary incidences, counting
parallel copies. Only the constraint on coincident representatives
uses the simple support. -/

namespace MultiTotal.Group

open Finset
open scoped Classical
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]
    {A : Finset V} {H : SimpleGraph V} [DecidableRel H.Adj]
    {b p : ℕ} {w : V → ℕ}

def loadAt (A : Finset V) (w : V → ℕ) (f : V → C) (c : C) : ℕ :=
  ∑ v ∈ A.filter (fun v => f v = c), w v

omit [DecidableEq V] in
theorem light_vertex (live : A.Nonempty)
    (edges : (∑ x ∈ A, (A.filter (H.Adj x)).card) ≤ 2*b) :
    ∃ x ∈ A, ((A.filter (H.Adj x)).card : ℝ) ≤ Real.sqrt (2*(b:ℝ)) := by
  obtain ⟨x,hx,small⟩ := exists_min_image A (fun x => (A.filter (H.Adj x)).card) live
  have cost : (A.filter (H.Adj x)).card^2 ≤ 2*b := by
    refine le_trans ?_ edges
    rw [sq]
    refine le_trans (Nat.mul_le_mul_right _ (card_filter_le A (H.Adj x))) ?_
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun y hy => small y hy)
  exact ⟨x,hx,Real.le_sqrt_of_sq_le (by exact_mod_cast cost)⟩

omit [DecidableEq V] in
private theorem heavy_count [Fintype C] (f : V → C)
    (pp : 0 < (p:ℝ)) (sum : ∑ x ∈ A, w x ≤ b) :
    (((univ.filter fun c => (p:ℝ)/200 < loadAt A w f c).card : ℕ) : ℝ)
      ≤ 200*(b:ℝ)/p := by
  let B := univ.filter fun c => (p:ℝ)/200 < loadAt A w f c
  have total : ∑ c ∈ B, loadAt A w f c ≤ b := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun c _ _ => Nat.zero_le _)) ?_
    unfold loadAt
    rw [sum_fiberwise]
    exact sum
  have paid : (B.card : ℝ)*(p/200 : ℝ) ≤ b := by
    have bd : (∑ _ ∈ B, (p:ℝ)/200) ≤ ∑ c ∈ B, (loadAt A w f c : ℝ) :=
      sum_le_sum fun c hc => (mem_filter.mp hc).2.le
    rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at bd
    exact bd.trans (Nat.cast_le.mpr total)
  apply (le_div_iff₀ pp).mpr
  change (B.card : ℝ)*p ≤ _
  linarith only [paid]

omit [DecidableEq V] in
theorem vacant [Fintype C] (f : V → C) (D : Finset V)
    (pp : 0 < (p:ℝ)) (sum : ∑ x ∈ A, w x ≤ b)
    (few : (D.card : ℝ) ≤ Real.sqrt (2*(b:ℝ)))
    (space : 200*(b:ℝ)/p + Real.sqrt (2*(b:ℝ)) < Fintype.card C) :
    ∃ c : C, (loadAt A w f c : ℝ) ≤ (p:ℝ)/200 ∧ ∀ x ∈ D, f x ≠ c := by
  let B := univ.filter fun c => (p:ℝ)/200 < loadAt A w f c
  have small : ((B ∪ D.image f).card : ℝ) < Fintype.card C := by
    refine lt_of_le_of_lt ?_ space
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add (heavy_count f pp sum) ((Nat.cast_le.mpr card_image_le).trans few)
  have miss : ¬ (univ : Finset C) ⊆ B ∪ D.image f := by
    intro inc
    have bad := card_le_card inc
    rw [card_univ] at bad
    exact small.not_ge (Nat.cast_le.mpr bad)
  obtain ⟨c,_,out⟩ := not_subset.mp miss
  refine ⟨c,le_of_not_gt (fun h => out (mem_union_left _
    (mem_filter.mpr ⟨mem_univ _,h⟩))),?_⟩
  exact fun v hv eq => out (mem_union_right _ (mem_image.mpr ⟨v,hv,eq⟩))

end
end MultiTotal.Group
