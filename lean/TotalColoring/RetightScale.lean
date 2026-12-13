import TotalColoring.FlowLateNumbers
import TotalColoring.CoresBounds

/-! Threshold for the ordinary and bipartite boundary counts after
painting. The correction for a single color is fixed before the degree. -/

namespace TotalColoring

open Host
noncomputable section

structure RetightScale (a : CoreAllowances) (w ε : ℝ) (d : ℕ) : Prop where
  dp : 0 < d
  wp : 0 < w
  step : 160*w ≤ a.μ
  ep : 0 < ε
  tiny : ε ≤ w^2
  cut : 8*ε ≤ w
  thin : a.μ*((pairCap:ℝ)+6) ≤ 1/100
  room : (d:ℝ)^((19:ℝ)/20) + 2*((pairCap:ℝ)+6) + pairCap ≤ w*d/2

variable {a : CoreAllowances} {w ε : ℝ} {d : ℕ}

theorem retight_scale (wp : 0 < w) (step : 160*w ≤ a.μ)
    (ep : 0 < ε) (tiny : ε ≤ w^2) (thin : a.μ*((pairCap:ℝ)+6) ≤ 1/100) :
    ∃ D : ℕ, ∀ d ≥ D, RetightScale a w ε d := by
  let B := 2*((pairCap:ℝ)+6) + pairCap
  obtain ⟨N,high⟩ := exists_nat_ge ((4/w)^20)
  obtain ⟨M,need⟩ := exists_nat_ge (4*B/w)
  refine ⟨max 1 (max N M),?_⟩
  intro d hd
  obtain ⟨one,rest⟩ := max_le_iff.mp hd
  obtain ⟨big,m⟩ := max_le_iff.mp rest
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have small : 8*ε ≤ w := by
    have le : 8*w ≤ 1 := by linarith only [step,a.small]
    linarith only [tiny,mul_le_mul_of_nonneg_right le wp.le]
  refine ⟨one,wp,step,ep,tiny,small,thin,?_⟩
  have le := Real.rpow_le_rpow (by positivity) (high.trans (Nat.cast_le.mpr big))
    (by norm_num : (0:ℝ) ≤ 1/20)
  rw [← Real.rpow_natCast_mul (by positivity)] at le
  norm_num at le
  have fee := mul_le_mul_of_nonneg_right ((div_le_iff₀ wp).mp le)
    (Real.rpow_nonneg pos.le (19/20:ℝ))
  rw [mul_right_comm _ w, ← Real.rpow_add pos, show (1:ℝ)/20 + 19/20 = 1 by norm_num,
    Real.rpow_one] at fee
  have enough := (div_le_iff₀ wp).mp (need.trans (Nat.cast_le.mpr m))
  unfold B at enough
  linarith only [fee,enough]

namespace RetightScale

variable (scale : RetightScale a w ε d)

include scale

theorem small : 6*ε ≤ 1 := by linarith only [scale.cut,scale.step,a.small]

theorem size : 3*ε ≤ 100*w := by linarith only [scale.cut,scale.wp]

theorem ordinary {u y : ℝ} (load : u ≤ 100*w*d^2)
    (count : y ≤ u/d + (d:ℝ)^((19:ℝ)/20)) : y + 5 ≤ 101*w*d := by
  have base : u/d ≤ 100*w*d := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr scale.dp)]
    linarith only [load]
  linarith only [base,count,scale.room,Nat.cast_nonneg (α := ℝ) pairCap,
    mul_nonneg scale.wp.le (Nat.cast_nonneg (α := ℝ) d)]

theorem paired {u y : ℝ} (load : u ≤ 2*ε*d^2)
    (count : y ≤ 2*(u/d) + (d:ℝ)^((19:ℝ)/20)) :
    y + 2*((pairCap:ℝ)+6) + pairCap ≤ w*d := by
  have base : u/d ≤ 2*ε*d := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr scale.dp)]
    linarith only [load]
  linarith only [base,count,scale.room,mul_le_mul_of_nonneg_right scale.cut
    (Nat.cast_nonneg (α := ℝ) d)]

end RetightScale

end
end TotalColoring
