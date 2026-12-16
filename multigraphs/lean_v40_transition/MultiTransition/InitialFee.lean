import MultiTransition.LogPowers

/-! The two errors at entry fit the initial allowance before any
stage of the iteration. -/

namespace MultiTotal.Transition

open Real Filter

theorem initial_fee {z : ℝ} (zp : 0 < z) :
    ∀ᶠ d : ℕ in atTop, 5/((d-1:ℕ):ℝ) + (d:ℝ)^(-(1:ℝ)/8)/z ≤ (d:ℝ)^(-(1:ℝ)/9) := by
  filter_upwards [eventually_ge_atTop 2,
    fixed_cost (a := -1) (b := -1/9) (C := 10) (ε := 1/2)
      (by norm_num) (by norm_num) (by norm_num),
    fixed_cost (a := -1/8) (b := -1/9) (C := 1/z) (ε := 1/2)
      (by norm_num) (by positivity) (by norm_num)] with d hd left right
  have two : (2:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  have cost : 5/((d-1:ℕ):ℝ) ≤ 10*(d:ℝ)^(-(1:ℝ)) := by
    rw [rpow_neg dp.le,rpow_one,← div_eq_mul_inv,Nat.cast_sub (by omega),Nat.cast_one]
    exact (div_le_div_iff₀ (by linarith) dp).mpr (by linarith)
  rw [one_div,inv_mul_eq_div] at right
  linarith only [cost.trans left,right]

end MultiTotal.Transition
