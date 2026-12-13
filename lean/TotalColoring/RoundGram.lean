import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bound on the row inner products controls every principal
sum. Summing the selected rows first allows the matrix to be
signed and need not assume symmetry. -/

namespace TotalColoring.Round

open Finset
noncomputable section

variable {V : Type} [Fintype V]

def gram (B : V → V → ℝ) (x y : V) := ∑ z, B x z * B y z

theorem gram_sum (B : V → V → ℝ) (U : Finset V) :
    (∑ z, (∑ x ∈ U, B x z) ^ 2) = ∑ x ∈ U, ∑ y ∈ U, gram B x y := by
  have row (x : V) : (∑ y ∈ U, gram B x y) = ∑ z, B x z * ∑ y ∈ U, B y z := by
    simp only [gram, Finset.mul_sum]
    rw [sum_comm]
  simp_rw [row]
  rw [sum_comm (s := U)]
  simp only [← sum_mul, pow_two]

theorem gram_bound (B W : V → V → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (row : ∀ x, ∑ y, |W x y| ≤ a) (close : ∀ x y, |gram B x y - W x y| ≤ b)
    (U : Finset V) :
    |∑ x ∈ U, ∑ y ∈ U, B x y| ≤ (Real.sqrt a + Real.sqrt (U.card * b)) * U.card := by
  have per (x : V) : (∑ y ∈ U, gram B x y) ≤ a + U.card * b := by
    calc
      _ ≤ ∑ y ∈ U, (|W x y| + b) := by
        apply sum_le_sum
        intro y _
        linarith only [(abs_le.mp (close x y)).2, le_abs_self (W x y)]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        exact add_le_add_left ((sum_le_sum_of_subset_of_nonneg (subset_univ U)
          (fun y _ _ => abs_nonneg (W x y))).trans (row x)) _
  let f (z : V) := ∑ x ∈ U, B x z
  have energy : (∑ z ∈ U, f z ^ 2) ≤ (U.card : ℝ) * (a + U.card * b) := by
    calc
      _ ≤ ∑ z, f z ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ U) fun z _ _ => sq_nonneg _
      _ = ∑ x ∈ U, ∑ y ∈ U, gram B x y := gram_sum B U
      _ ≤ ∑ _x ∈ U, (a + U.card * b) := sum_le_sum fun x _ => per x
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have cauchy : (∑ z ∈ U, f z) ^ 2 ≤ U.card * ∑ z ∈ U, f z ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) f
  have roots : a + U.card * b ≤ (Real.sqrt a + Real.sqrt (U.card * b)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hb)]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, sum_comm]
  refine cauchy.trans (le_trans (mul_le_mul_of_nonneg_left energy (Nat.cast_nonneg _)) ?_)
  rw [← mul_assoc, ← pow_two, mul_pow, mul_comm _ ((U.card : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_left roots (sq_nonneg _)

end
end TotalColoring.Round
