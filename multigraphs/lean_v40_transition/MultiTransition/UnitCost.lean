import MultiTransition.LogPowers
import MultiTransition.Selection

/-! A fixed multiple of the eighth-power rounding error times
the largest stage degree fits into the local allowance. -/

namespace MultiTotal.Transition

open Real Filter TotalColoring.Round TotalColoring.Split Division

theorem unit_cost {δ C : ℝ} (pos : 0 < δ) (cp : 0 < C) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℕ, δ*d/3 ≤ (t:ℝ) →
      C * ((log d)^6 * eighth d) ≤ (d:ℝ)^(-(1:ℝ)/9)*t := by
  filter_upwards [log_cost 6 (by norm_num : (7:ℝ)/8 < 8/9) cp
    (by positivity : 0 < δ/3),eventually_ge_atTop 1] with d h one
  intro t room
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  rw [← mul_assoc]
  refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left room
    (Real.rpow_nonneg dp.le _)))
  rw [show (8:ℝ)/9 = -(1:ℝ)/9 + 1 by norm_num,rpow_add dp,rpow_one]
  ring

theorem stage_terms :
    ∀ᶠ d : ℕ in atTop, 1 ≤ err d ∧ err d ≤ eighth d ∧
      1 ≤ (log d)^6 ∧ (stageCount d:ℝ) ≤ 2*(log d)^6 := by
  obtain ⟨A,high⟩ := exists_nat_ge (exp 1)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 1] with d hd one
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have large : 1 ≤ log d := exp_le_exp.mp (by rw [exp_log dp]; exact high.trans (Nat.cast_le.mpr hd))
  have ln := one_le_pow₀ large (n := 6)
  have ceil : (stageCount d:ℝ) < log d^6 + 1 := Nat.ceil_lt_add_one (by positivity)
  exact ⟨one_le_rpow (Nat.one_le_cast.mpr one) (by norm_num),
    rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr one) (by norm_num),ln,
    by linarith only [ceil,ln]⟩

end MultiTotal.Transition
