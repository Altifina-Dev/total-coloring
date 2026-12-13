import TotalColoring.FlowTailLog

/-! The tail with exponential tilt one is small enough once
ν times the seventh power of the logarithm is at least 144. -/

namespace TotalColoring.Flow

open Real Selection

variable {w t ν : ℝ}

theorem tail_rate (wp : 0 < w) (one : 1 ≤ t) (tw : t = log (1/w^2))
    (wide : 144 ≤ ν*t^7) (small : w*t^24 ≤ 1/10^32) :
    exp (-(1*ν) / (16 * tailTheta w)) / tailTheta w ≤
      (w^2)^2 / (200 * lambdaBeta ((w^2)^2) (w^2/10000000000000)) := by
  have tp := zero_lt_one.trans_le one
  have wsmall : w ≤ 1/10^32 :=
    (le_mul_of_one_le_right wp.le (one_le_pow₀ one)).trans small
  have short : w*t^8 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide : 8 ≤ 24)) wp.le).trans
      (small.trans (by norm_num))
  have rate : -(1*ν) / (16 * (1/t^8)) ≤ -(9*t) := by
    rw [show -(1*ν) / (16 * (1/t^8)) = -(ν*t^8/16) by field_simp]
    linarith only [mul_le_mul_of_nonneg_right wide tp.le]
  have drop : exp (-(9*t)) = (w^2)^9 := by
    calc
      _ = exp (-t)^9 := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      _ = _ := by rw [exp_neg, tw, exp_log (by positivity), inv_div, div_one]
  rw [tailTheta, ← tw, tail_cost_eq wp]
  calc
    _ ≤ exp (-(9*t)) / (1/t^8) :=
      div_le_div_of_nonneg_right (exp_le_exp.mpr rate) (by positivity)
    _ = w^16 * (w * (w*t^8)) := by rw [drop, div_eq_mul_inv, inv_div, div_one]; ring
    _ ≤ w^16 * (1/10^32) := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right wp.le short).trans wsmall) (by positivity)
    _ = _ := by ring

theorem tail_mean (wp : 0 < w) (one : 1 ≤ t) (tw : t = log (1/w^2))
    (small : w*t^24 ≤ (ν/(16 * exp 1))/(1600*(10000000000000+3))) :
    8 * (200*w) * (log (1/(w^2/10000000000000)) + 2) ≤ ν/(16 * exp 1) := by
  have bound : log (1/(w^2/10000000000000)) + 2 ≤ (10000000000000+3)*t := by
    rw [show 1/(w^2/10000000000000) = (1/w^2)*10000000000000 by field_simp,
      log_mul (by positivity) (by norm_num), ← tw]
    linarith only [one, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10000000000000)]
  have up : t ≤ t^24 := (pow_one t).symm.trans_le (pow_le_pow_right₀ one (by decide))
  refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 8*(200*w))).trans ?_
  rw [le_div_iff₀ (by norm_num)] at small
  linarith only [small, mul_le_mul_of_nonneg_left up wp.le]

end TotalColoring.Flow
