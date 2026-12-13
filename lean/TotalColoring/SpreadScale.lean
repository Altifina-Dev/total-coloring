import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! Section 6. A palette of size 2^k starts with weight budget
12 times its size. When the fourth root of that budget is below
85, a fixed bound suffices for all subsequent subdivisions. -/

namespace TotalColoring.Spread

noncomputable def root (k : ℕ) := ((12 : ℝ) * (2 : ℝ) ^ k) ^ ((1 : ℝ) / 4)

theorem root_nonneg (k : ℕ) : 0 ≤ root k := by
  unfold root
  positivity

theorem root_fourth (k : ℕ) : root k ^ 4 = 12 * (2 : ℝ) ^ k := by
  unfold root
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem root_double (k : ℕ) : 2 * root k ^ 4 = root (k+1) ^ 4 := by
  rw [root_fourth, root_fourth, pow_succ]
  ring

theorem root_zero : root 0 < 85 := by
  by_contra! h
  have le := pow_le_pow_left₀ (by norm_num) h 4
  rw [root_fourth] at le
  norm_num at le

theorem root_small {k : ℕ} (h : root k < 85) :
    root k ^ 4 + 85 * root k ^ 3 ≤ 2 * 85 ^ 4 := by
  refine (add_le_add (pow_le_pow_left₀ (root_nonneg k) h.le 4)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (root_nonneg k) h.le 3) (by norm_num))).trans ?_
  norm_num

end TotalColoring.Spread
