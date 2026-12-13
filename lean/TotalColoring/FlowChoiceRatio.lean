import TotalColoring.FlowChoiceLocal
import Mathlib.Data.Nat.Factorial.Basic

/-! A rational version of the exponential bound on the price of
k further hits. It suffices to have 6 t ≤ r k for a test ratio r. -/

namespace TotalColoring.FlowChoice

private theorem exp_one : Real.exp 1 ≤ 3 := by
  have six : Real.exp (1 / 6) ≤ 6 / 5 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  calc
    _ = Real.exp (1 / 6) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le six _
    _ ≤ _ := by norm_num

theorem price_ratio {t r : ℝ} {k : ℕ} (tn : 0 ≤ t) (kp : 0 < k)
    (ratio : 6 * t ≤ r * k) :
    (2 * t) ^ k / k.factorial ≤ r ^ k := by
  have pos : 0 < (k : ℝ) := Nat.cast_pos.mpr kp
  have cost : (k : ℝ) ^ k / k.factorial ≤ 3 ^ k := by
    refine (Real.pow_div_factorial_le_exp _ pos.le k).trans ?_
    rw [← mul_one (k : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_one _
  calc
    _ = (2 * t / k) ^ k * ((k : ℝ) ^ k / k.factorial) := by
      rw [← mul_div_assoc, ← mul_pow, div_mul_cancel₀ _ pos.ne']
    _ ≤ (2 * t / k) ^ k * 3 ^ k := mul_le_mul_of_nonneg_left cost (by positivity)
    _ = (6 * t / k) ^ k := by rw [← mul_pow]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ pos).mpr ratio) _

end TotalColoring.FlowChoice
