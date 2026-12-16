import MultiTransition.Fees
import MultiTransition.UnitCost
import MultiFactors.Large

/-! A single degree threshold controls the accumulation over all
stages. The number of stages depends on the degree, never the order. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

open Real Filter

private theorem peak {b : ℝ} (bp : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ i : ℕ, i ≤ 2*stageCount d+1 →
      (2*(i:ℝ)+1)^2*localFee d ≤ b/6 ∧ pointFee d i ≤ tolerance d := by
  have cmp := log_cost 12 (by norm_num : -(1:ℝ)/9 < 0)
    (by norm_num : (0:ℝ) < 121) (show 0 < b/6 by positivity)
  have fine := log_cost 7 (by norm_num : -(1:ℝ)/9 < 0)
    (by norm_num : (0:ℝ) < 22) (by norm_num : (0:ℝ) < 1)
  obtain ⟨A,high⟩ := exists_nat_ge (exp 1)
  filter_upwards [cmp,fine,stage_terms,eventually_ge_atTop A,
    eventually_ge_atTop 1] with d h k tr hd one
  intro i low
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have lp : 0 < log d := zero_lt_one.trans_le (exp_le_exp.mp
    (by rw [exp_log dp]; exact high.trans (Nat.cast_le.mpr hd)))
  have cap : 2*(i:ℝ)+1 ≤ 11*(log d)^6 := by
    have low' : (i:ℝ) ≤ 2*(stageCount d:ℝ)+1 := by exact_mod_cast low
    linarith only [low',tr.2.2.1,tr.2.2.2]
  rw [rpow_zero,mul_one] at h k
  constructor
  · refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_right _ (rpow_nonneg dp.le _)
    exact (pow_le_pow_left₀ (by positivity) cap 2).trans_eq (by ring)
  · rw [tolerance,le_div_iff₀ (by positivity),pointFee,localFee]
    refine le_trans ?_ k
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cap (rpow_nonneg dp.le _))
      (show 0 ≤ 2*log d by positivity)).trans_eq (by ring)

theorem fees_fit {b c : ℝ} (bp : 0 < b) (cn : 0 ≤ c) (small : c ≤ b/6) :
    ∀ᶠ d : ℕ in atTop, ∀ q i : ℕ, q*i ≤ d → i ≤ 2*stageCount d+1 →
      cellFee d q i b c ≤ b ∧ pointFee d i ≤ tolerance d := by
  filter_upwards [peak bp,eventually_ge_atTop 1] with d h one
  intro q i remain steps
  obtain ⟨pay,low⟩ := h i steps
  have frac : (q:ℝ)*i/d ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr one)).mpr (by exact_mod_cast remain)
  have part := (mul_le_of_le_one_right cn frac).trans small
  refine ⟨?_,low⟩
  unfold cellFee
  linarith only [part,pay]


end
end MultiTotal.Transition
