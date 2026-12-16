import MultiTransition.LogPowers
import TotalColoring.SplitError

/-! Uniform room for the issued names from previous stages. The
number of factors is inversely proportional to the stage count,
while the accumulated degree error grows linearly in that count. -/

namespace MultiTotal.Transition

open Real Filter Division TotalColoring.Split

noncomputable def earlierCost (d i : ℕ) : ℝ := 1 + (i:ℝ)*(22*err d+2)

theorem past_limit {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∀ q g i : ℕ, q*stageCount d ≤ d → δ*d/2 ≤ (g:ℝ) →
      i ≤ 2*stageCount d+1 → (q:ℝ) + earlierCost d i ≤ (g:ℝ)/4 ∧
        20*err d ≤ (g:ℝ)/20 ∧ δ*d/3 ≤ ((g-q:ℕ):ℝ) := by
  obtain ⟨A,high⟩ := exists_nat_ge (exp (max 1 (16/δ)))
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 1,
    log_cost 6 (by norm_num : (3:ℝ)/4 < 1) (by norm_num : (0:ℝ) < 121)
      (by positivity : 0 < δ/16)] with d hd one cost
  intro q g i width start steps
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have large : max 1 (16/δ) ≤ log d := exp_le_exp.mp (by
    rw [exp_log dp]
    exact high.trans (Nat.cast_le.mpr hd))
  obtain ⟨lo,inv⟩ := max_le_iff.mp large
  have sixth : log d ≤ (log d)^6 := by
    simpa using pow_le_pow_right₀ lo (show 1 ≤ (6:ℕ) by decide)
  have low : 16/δ ≤ (stageCount d:ℝ) := (inv.trans sixth).trans (Nat.le_ceil _)
  have factors : (q:ℝ) ≤ δ*d/16 := by
    have mul : (q:ℝ) * stageCount d ≤ d := by exact_mod_cast width
    have le := (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg q)).trans mul
    rw [← mul_div_assoc,div_le_iff₀ pos] at le
    linarith only [le]
  have ceil : (stageCount d:ℝ) < (log d)^6 + 1 := Nat.ceil_lt_add_one (by positivity)
  have count : (i:ℝ) ≤ 5*(log d)^6 := by
    have step : (i:ℝ) ≤ 2*(stageCount d:ℝ)+1 := by exact_mod_cast steps
    linarith only [step,ceil,lo,sixth]
  have floor : 1 ≤ err d := one_le_rpow (Nat.one_le_cast.mpr one) (by norm_num)
  have paid := mul_le_mul count (by linarith only [floor] : 22*err d+2 ≤ 24*err d)
    (by linarith only [floor]) (by positivity)
  have big := le_mul_of_one_le_left (zero_le_one.trans floor) (lo.trans sixth)
  rw [rpow_one] at cost
  change 121 * (log d)^6 * err d ≤ δ/16 * d at cost
  have past : earlierCost d i ≤ δ*d/16 := by
    unfold earlierCost
    linarith only [paid,big,floor,cost]
  have qg : q ≤ g := Nat.cast_le (α := ℝ) |>.mp (by linarith only [factors,start,Nat.cast_nonneg (α := ℝ) g])
  rw [Nat.cast_sub qg]
  exact ⟨by linarith only [factors,past,start],by linarith only [big,cost,start,floor],
    by linarith only [factors,start,floor,cost,big]⟩

end MultiTotal.Transition
