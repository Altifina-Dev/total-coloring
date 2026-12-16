import MultiFactors.Power
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A common asymptotic comparison for the logarithmic number
of stages and the negative powers used as error allowances. -/

namespace MultiTotal.Transition

open Real Filter

theorem log_cost (m : ℕ) {a b C ε : ℝ} (ab : a < b) (_cp : 0 < C) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, C * (log d)^m * (d:ℝ)^a ≤ ε * (d:ℝ)^b := by
  let x := (b-a)/((m:ℝ)+1)
  have xp : 0 < x := div_pos (sub_pos.mpr ab) (by positivity)
  have co : 0 < ε*x^(m+1) := by positivity
  obtain ⟨A,high⟩ := exists_nat_ge (exp (C/(ε*x^(m+1))))
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop 1] with d hd one
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have ln : 0 ≤ log d := log_nonneg (by exact_mod_cast one)
  have low : C/(ε*x^(m+1)) ≤ log d := by
    apply exp_le_exp.mp
    rw [exp_log dp]
    exact high.trans (Nat.cast_le.mpr hd)
  have base : C * (log d)^m ≤ ε * (d:ℝ)^(b-a) := by
    calc
      _ ≤ (log d * (ε*x^(m+1))) * (log d)^m := by
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ co).mp low) (by positivity)
      _ = ε * (x * log d)^(m+1) := by rw [mul_pow,pow_succ (log d)]; ring
      _ ≤ ε * exp (x * log d)^(m+1) := by
        gcongr
        linarith only [add_one_le_exp (x * log d)]
      _ = _ := by
        rw [← exp_nat_mul,rpow_def_of_pos dp]
        have eq : ((m:ℝ)+1)*x = b-a := by unfold x; field_simp
        rw [Nat.cast_add,Nat.cast_one,← mul_assoc,eq,mul_comm (b-a)]
  refine (mul_le_mul_of_nonneg_right base (Real.rpow_nonneg dp.le a)).trans_eq ?_
  rw [mul_assoc,← rpow_add dp,sub_add_cancel]

theorem fixed_cost {a b C ε : ℝ} (ab : a < b) (_cp : 0 < C) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, C * (d:ℝ)^a ≤ ε * (d:ℝ)^b := by
  simpa only [pow_zero,mul_one] using log_cost 0 ab _cp ep

end MultiTotal.Transition
