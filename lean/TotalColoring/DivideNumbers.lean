import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical bounds for the division lemma. The weighted event counts
decrease by at least a factor of two from each scale to the next. -/

namespace TotalColoring.Divide

open Finset Real

variable {s : ℝ}

/-- Two cubings of the elementary exponential bound suffice. -/
theorem exp_lower (hs : 85 ≤ s) : 8000 * s ^ 6 ≤ exp (s ^ 2 / 4) := by
  have pos : 0 ≤ s := by linarith
  have low : s ≤ exp (s ^ 2 / 36) := by
    nlinarith only [Real.add_one_le_exp (s ^ 2 / 36), hs, sq_nonneg (s - 85)]
  have mid : 20 * s ^ 2 ≤ exp (s ^ 2 / 12) := by
    calc
      _ ≤ s * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hs]) (sq_nonneg _)
      _ = s ^ 3 := by ring
      _ ≤ exp (s ^ 2 / 36) ^ 3 := pow_le_pow_left₀ pos low 3
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc
    _ = (20 * s ^ 2) ^ 3 := by ring
    _ ≤ exp (s ^ 2 / 12) ^ 3 := pow_le_pow_left₀ (by positivity) mid 3
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem ratio_half (hs : 85 ≤ s) : (2 : ℝ) ^ 4 * exp (-(s ^ 2 / 4)) ≤ 1 / 2 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num)]
  nlinarith only [Real.add_one_le_exp (s ^ 2 / 4), hs, sq_nonneg (s - 85)]

theorem weight_half (hs : 85 ≤ s) (j : ℕ) :
    exp (-(s ^ 2) * (j + 1) / 4) ≤ 1 / 2 := by
  have le : -(s ^ 2) * (j + 1) / 4 ≤ -(s ^ 2 / 4) := by
    linarith only [mul_nonneg (sq_nonneg s) (Nat.cast_nonneg (α := ℝ) j)]
  exact (Real.exp_le_exp.mpr le).trans (by
    linarith only [ratio_half hs, exp_pos (-(s ^ 2 / 4))])

private theorem geometric (u : ℕ → ℝ) (nn : ∀ j, 0 ≤ u j)
    (step : ∀ j, u (j + 1) ≤ u j * (1 / 2)) (n : ℕ) :
    ∑ j ∈ range n, u j ≤ 2 * u 0 := by
  have tail : (∑ j ∈ range n, u j) + 2 * u n ≤ 2 * u 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [ih, step n]
  linarith only [tail, nn n]

theorem weight_sum (hs : 85 ≤ s) (n : ℕ) :
    (∑ j ∈ range n, (200 * s ^ 4 * (2 : ℝ) ^ (4 * j)) * exp (-(s ^ 2) * (j + 1) / 4)) ≤
      1 / (20 * s ^ 2) := by
  let u (j : ℕ) := (200 * s ^ 4 * (2 : ℝ) ^ (4 * j)) * exp (-(s ^ 2) * (j + 1) / 4)
  have pos : 0 < s := by linarith
  have nn (j : ℕ) : 0 ≤ u j := by unfold u; positivity
  have step (j : ℕ) : u (j + 1) ≤ u j * (1 / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ratio_half hs) (nn j))
    apply le_of_eq
    unfold u
    rw [Nat.cast_add, Nat.cast_one, Nat.mul_add, Nat.mul_one, pow_add,
      show -(s ^ 2) * ((j : ℝ) + 1 + 1) / 4 =
        -(s ^ 2) * (j + 1) / 4 + -(s ^ 2 / 4) by ring, exp_add]
    ring
  refine (geometric u nn step n).trans ?_
  have first : 2 * u 0 = 400 * s ^ 4 / exp (s ^ 2 / 4) := by
    simp only [u, Nat.cast_zero, zero_add, mul_one, mul_zero, pow_zero]
    rw [neg_div, exp_neg, div_eq_mul_inv]
    ring
  rw [first, div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [exp_lower hs]

end TotalColoring.Divide
