import MultiBalance.PaperChoices
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Choose the first density parameter after fixing the allowed light
weight. The exponential decay of z pays for the cube of the logarithmic
threshold even when that threshold must be arbitrarily small. -/

namespace MultiTotal.Graph

open Filter

theorem transfer_constants (ν : ℝ) (vp : 0 < ν) :
    ∃ z a ρ : ℝ, 0 < z ∧ a ≤ 1/10000 ∧ 100*z ≤ ρ ∧ ρ ≤ a/400 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧
      z^2 ≤ weightThreshold z ∧ 40 * weightThreshold z ≤ ν ∧
      12800 * weightThreshold z ≤ ν^2 := by
  let b := min (1/10000) (min (ν/40) (ν^2/12800))
  have bp : 0 < b := by unfold b; positivity
  have decay : ∀ᶠ t : ℝ in atTop, t^24 * Real.exp (-t) < 1/(10000*2^24) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 24).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/(10000*2^24)))
  obtain ⟨D,large,fast⟩ := ((eventually_ge_atTop (max 1 (1/b))).and decay).exists
  obtain ⟨one,inv⟩ := max_le_iff.mp large
  have dp : 0 < D := zero_lt_one.trans_le one
  let z := Real.exp (-D)
  have zp : 0 < z := Real.exp_pos _
  have eq : weightThreshold z = 1/(2*D)^8 := by
    have id : 1/z^2 = Real.exp (2*D) := by
      unfold z
      rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]
      norm_num
    rw [weightThreshold, id, Real.log_exp]
  have pos : 0 < weightThreshold z := by rw [eq]; positivity
  have upper : weightThreshold z ≤ b := by
    have power := pow_le_pow_right₀ (show 1 ≤ 2*D by linarith only [one])
      (show (1:ℕ) ≤ 8 by decide)
    rw [pow_one] at power
    rw [eq, div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' bp).mp (inv.trans (by linarith only [dp,power]))
  obtain ⟨tiny,left,right⟩ := (show weightThreshold z ≤ 1/10000 ∧
      weightThreshold z ≤ ν/40 ∧ weightThreshold z ≤ ν^2/12800 by
    simpa only [b, le_min_iff] using upper)
  have cube : 100*z ≤ (weightThreshold z)^3/100 := by
    change D^24 * z < 1/(10000*2^24) at fast
    rw [eq, div_pow, one_pow, le_div_iff₀ (by norm_num : (0:ℝ) < 100),
      le_div_iff₀ (by positivity), ← pow_mul, mul_pow, show (8:ℕ)*3 = 24 by decide]
    linarith only [fast]
  have small : weightThreshold z ≤ 1 := tiny.trans (by norm_num)
  have sq : (weightThreshold z)^2 ≤ weightThreshold z := by
    nlinarith only [pos,small]
  have third : (weightThreshold z)^3 ≤ weightThreshold z := by
    nlinarith only [mul_le_mul_of_nonneg_right sq pos.le, sq]
  have bound : z ≤ weightThreshold z := by linarith only [cube,third,pos]
  refine ⟨z,1/10000,1/4000000,zp,le_rfl,?_,by norm_num,pos,cube,
    (pow_le_pow_left₀ zp.le bound 2).trans sq,?_,?_⟩
  · exact cube.trans ((div_le_div_of_nonneg_right
      (pow_le_pow_left₀ pos.le tiny 3) (by norm_num : (0:ℝ) ≤ 100)).trans (by norm_num))
  · linarith only [left]
  · linarith only [right]

end MultiTotal.Graph
