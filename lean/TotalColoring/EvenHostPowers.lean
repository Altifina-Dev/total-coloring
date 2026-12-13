import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical bounds for the deterministic use of the sampled set W. -/

namespace TotalColoring.EvenHost

noncomputable section

def error (d : ℕ) := (d : ℝ) ^ ((3 : ℝ) / 4)

def rate (d : ℕ) := (d : ℝ) ^ (-(1 : ℝ) / 8)

def scale (d : ℕ) := (d : ℝ) ^ ((7 : ℝ) / 8)

variable {d : ℕ}

theorem mean_eq (pos : 0 < d) : (d : ℝ) * rate d = scale d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast pos
  unfold rate scale
  rw [show (7 : ℝ) / 8 = 1 + -1 / 8 by norm_num, Real.rpow_add hd, Real.rpow_one]

theorem separated (pos : 0 < d) (large : 37 ^ 8 ≤ d) : 37 * error d ≤ scale d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast pos
  have le : (37 : ℝ) ^ (8 : ℕ) ≤ d := by exact_mod_cast large
  have root := Real.rpow_le_rpow (by positivity) le (show 0 ≤ (1 : ℝ) / 8 by norm_num)
  rw [← Real.rpow_natCast_mul (by norm_num)] at root
  norm_num at root
  unfold error scale
  rw [show (7 : ℝ) / 8 = 1 / 8 + 3 / 4 by norm_num, Real.rpow_add hd]
  exact mul_le_mul_of_nonneg_right root (by positivity)

theorem sample_cap {n m : ℕ} {L : ℝ} (pos : 0 < d) (large : 37 ^ 8 ≤ d)
    (hl : 1 ≤ L) (size : (n : ℝ) ≤ 2002 * L * d)
    (close : |(m : ℝ) - n * rate d| ≤ error d) :
    (m : ℝ) ≤ 2003 * L * scale d := by
  have nn : 0 ≤ error d := by unfold error; positivity
  have pn : 0 ≤ rate d := by unfold rate; positivity
  have top := mul_le_mul_of_nonneg_right size pn
  rw [mul_assoc (2002 * L), mean_eq pos] at top
  have extra := mul_le_mul_of_nonneg_right hl (show 0 ≤ scale d by unfold scale; positivity)
  linarith only [top, extra, nn, separated pos large, (abs_le.mp close).2]

end

end TotalColoring.EvenHost
