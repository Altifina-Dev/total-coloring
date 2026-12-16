import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

/-!
# Summing successive choices

A row can depend on arbitrarily many earlier choices. A uniform bound on
each row sum therefore gives a product bound on the joint sum.
-/

namespace MultiTotal.Linked

open Finset
open scoped Classical
noncomputable section

variable {I Q : Type} [LinearOrder I] [Fintype I] [Fintype Q]

private def free (S : Finset I) (y : I → Q) : Finset (I → Q) :=
  univ.filter fun x => ∀ i ∉ S, x i = y i

private theorem fixed {S : Finset I} {i : I} (hi : i ∈ S) (y : I → Q) (q : Q) :
    (free S y).filter (fun x => x i = q) = free (S.erase i) (Function.update y i q) := by
  ext x
  simp only [free, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, hx⟩ k hk
    by_cases ki : k = i
    · subst k
      rw [hx, Function.update_self]
    · rw [Function.update_of_ne ki]
      exact h k fun h' => hk (mem_erase.mpr ⟨ki, h'⟩)
  · intro h
    constructor
    · intro k hk
      have ki : k ≠ i := fun eq => hk (eq.symm ▸ hi)
      exact (h k (fun h' => hk (mem_erase.mp h').2)).trans (Function.update_of_ne ki _ _)
    · exact (h i (notMem_erase _ _)).trans (Function.update_self ..)

theorem rows (f : I → (I → Q) → Q → ℝ) (a : I → ℝ)
    (nn : ∀ i x q, 0 ≤ f i x q) (an : ∀ i, 0 ≤ a i)
    (past : ∀ i x y, (∀ k < i, x k = y k) → ∀ q, f i x q = f i y q)
    (bound : ∀ i y, ∑ q, f i y q ≤ a i) :
    (∑ x : I → Q, ∏ i, f i x (x i)) ≤ ∏ i, a i := by
  by_cases exists_y : Nonempty (I → Q)
  case neg =>
    rw [sum_eq_zero (fun x _ => (exists_y ⟨x⟩).elim)]
    exact prod_nonneg fun i _ => an i
  suffices aux : ∀ S : Finset I, ∀ y : I → Q,
      (∑ x ∈ free S y, ∏ i ∈ S, f i x (x i)) ≤ ∏ i ∈ S, a i by
    simpa [free] using aux univ exists_y.some
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro y
    rcases S.eq_empty_or_nonempty with rfl | ne
    · have eq : free ∅ y = {y} := by
        ext x
        simp [free, funext_iff]
      simp [eq]
    let i := S.min' ne
    have hi : i ∈ S := S.min'_mem ne
    let T := S.erase i
    have split (q : Q) :
        (∑ x ∈ (free S y).filter (fun x => x i = q), ∏ k ∈ S, f k x (x k)) ≤
          f i y q * ∏ k ∈ T, a k := by
      let z := Function.update y i q
      calc
        _ = ∑ x ∈ (free S y).filter (fun x => x i = q), f i y q * ∏ k ∈ T, f k x (x k) := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨hy, eq⟩ := mem_filter.mp hx
          have before : ∀ k < i, x k = y k := fun k h =>
            (mem_filter.mp hy).2 k (fun hk => h.not_ge (S.min'_le k hk))
          rw [← mul_prod_erase S (fun k => f k x (x k)) hi, past i x y before, eq]
        _ ≤ _ := by
          rw [← mul_sum, fixed hi]
          exact mul_le_mul_of_nonneg_left (ih T (erase_ssubset hi) z) (nn i y q)
    rw [← sum_fiberwise_of_maps_to (g := fun x => x i) (fun _ _ => mem_univ _)]
    refine (sum_le_sum (fun q _ => split q)).trans ?_
    rw [← sum_mul, ← mul_prod_erase S a hi]
    exact mul_le_mul_of_nonneg_right (bound i y) (prod_nonneg fun k _ => an k)

end
end MultiTotal.Linked
