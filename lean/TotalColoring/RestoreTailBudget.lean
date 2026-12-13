import TotalColoring.SplitError
import Mathlib.Tactic.FieldSimp

/-! A tilt for a polynomial upper tail. With x the fourth root of
the degree, the bound is exp(-x²/(4C)) and dⁿ is at most exp(4nx). -/

namespace TotalColoring.Restore

open Real

theorem tail_budget (n : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧
      exp (h ^ 2 * (C * d) - h * Split.err d) * (d : ℝ) ^ n ≤ 1 := by
  let cutoff : ℝ := max 1 (4 * C * ((4 * n : ℕ) : ℝ))
  obtain ⟨D, large⟩ := exists_nat_gt (cutoff ^ 4)
  refine ⟨D, ?_⟩
  intro d hd
  let x := (d : ℝ) ^ ((1 : ℝ) / 4)
  have high : cutoff ≤ x := by
    have root := Real.rpow_le_rpow (by positivity) (large.le.trans (Nat.cast_le.mpr hd))
      (show 0 ≤ (1 : ℝ) / 4 by norm_num)
    have cn : 0 ≤ cutoff := zero_le_one.trans (le_max_left _ _)
    rw [← Real.rpow_natCast_mul cn, show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at root
    exact root
  obtain ⟨one, big⟩ := max_le_iff.mp high
  have xp := zero_lt_one.trans_le one
  have cpos := zero_lt_one.trans_le cp
  have degree : (d : ℝ) = x ^ 4 := by
    unfold x
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have err : Split.err d = x ^ 3 := by
    unfold Split.err x
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  let h := 1 / (2 * C * x)
  have tilt : h ^ 2 * (C * d) - h * Split.err d = -(x ^ 2 / (4 * C)) := by
    rw [degree, err]
    unfold h
    field_simp
    ring
  have poly : (d : ℝ) ^ n ≤ exp (((4 * n : ℕ) : ℝ) * x) := by
    rw [degree, ← pow_mul, Real.exp_nat_mul]
    exact pow_le_pow_left₀ xp.le (by linarith only [Real.add_one_le_exp x]) _
  have pay : ((4 * n : ℕ) : ℝ) * x ≤ x ^ 2 / (4 * C) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right big xp.le]
  refine ⟨h, by unfold h; positivity, ?_, ?_⟩
  · unfold h
    rw [div_le_one (by positivity)]
    linarith only [one, mul_le_mul_of_nonneg_right cp xp.le]
  · refine (mul_le_mul_of_nonneg_left poly (Real.exp_pos _).le).trans ?_
    rw [tilt, ← Real.exp_add, Real.exp_le_one_iff]
    linarith only [pay]

end TotalColoring.Restore
