import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Error propagation through one halving. The ratio 86/51 is the
largest factor for which the new error and half the inherited error
fit the coefficient 43/2. Comparing fourth powers suffices. -/

namespace TotalColoring.Split

noncomputable section

def err (k : ℕ) := (k : ℝ) ^ ((3 : ℝ) / 4)

theorem err_fourth {k : ℕ} {s : ℝ} (hs : 1 ≤ s) (scale : s ^ 4 = (k : ℝ)) :
    err k = s ^ 3 := by
  rw [err, ← scale, ← Real.rpow_natCast_mul (zero_le_one.trans hs),
    show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem err_mono {k l : ℕ} (le : k ≤ l) : err k ≤ err l :=
  Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr le) (by norm_num)

private theorem ratio : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 86 / 51 := by
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [← pow_mul, ← pow_mul, ← Real.rpow_mul_natCast (by norm_num),
    show (3 : ℝ) / 4 * ((2 * 2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  norm_num

theorem error_step {k : ℕ} (pos : 0 < k) {x y z t : ℝ} (ht : 0 ≤ t)
    (step : |x - y / 2| ≤ 2 * err (2 * k) * t)
    (old : |y - z| ≤ (43 / 2 : ℝ) * err (2 * k) * t) :
    |x - z / 2| ≤ (43 / 2 : ℝ) * err k * t := by
  have kp : (0 : ℝ) < k := by exact_mod_cast pos
  have growth : err (2 * k) ≤ 86 / 51 * err k := by
    rw [err, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) kp.le]
    exact mul_le_mul_of_nonneg_right ratio (Real.rpow_pos_of_pos kp _).le
  have budget := mul_le_mul_of_nonneg_right growth ht
  obtain ⟨stepLow, stepHigh⟩ := abs_le.mp step
  obtain ⟨oldLow, oldHigh⟩ := abs_le.mp old
  exact abs_le.mpr ⟨by linarith only [stepLow, oldLow, budget],
    by linarith only [stepHigh, oldHigh, budget]⟩

end
end TotalColoring.Split
