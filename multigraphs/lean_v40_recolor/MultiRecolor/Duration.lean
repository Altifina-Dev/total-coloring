import MultiSelected.Paper

/-! The numerical round bound for both choices of schedule. -/

namespace MultiTotal.Holder

open TotalColoring.Selection
noncomputable section

private theorem round_bound {ε g : ℝ} (pos : 0 < ε) (ep : ε ≤ 1) (gp : 0 < g)
    (tiny : g ≤ 1/1000) :
    ((MenuData.stepsAfterFirst ε g + 1 : ℕ) : ℝ) ≤ 11000000 / (ε*g)^2 := by
  have lg : g ≤ 1 := by linarith only [tiny]
  have eg : ε*g ≤ 1 := (mul_le_of_le_one_left gp.le ep).trans lg
  have le : (ε*g)^2 ≤ 1 := by nlinarith only [eg, mul_pos pos gp]
  have c := Nat.ceil_lt_add_one (show 0 ≤ (1+g)/((ε*g)^2/10000000) by positivity)
  rw [Nat.cast_add, Nat.cast_one, MenuData.stepsAfterFirst]
  refine le_trans (add_le_add_left c.le 1) ?_
  rw [div_div_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [add_mul, add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [le, tiny]

theorem duration_bound {z : ℝ} (zp : 0 < z) (le : z^2 ≤ 1) :
    (duration z : ℝ) ≤ 11000000 / (((z^2)^2)*Graph.gain z)^2 := by
  exact round_bound (by positivity)
    (by simpa only [one_pow] using pow_le_pow_left₀ (sq_nonneg z) le 2)
    (by unfold Graph.gain; positivity) (by unfold Graph.gain; linarith only [le])

theorem extra_le_duration {z : ℝ} {d r : ℕ} (zp : 0 < z) (le : z^2 ≤ 1)
    (dp : 0 < d) (pal : (1-Graph.gain z/4)*d ≤ r) :
    extra z d r + 1 ≤ duration z := by
  have gp : 0 < Graph.gain z := by unfold Graph.gain; positivity
  have gl : Graph.gain z ≤ 1 := by unfold Graph.gain; linarith only [le]
  have rp : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos (by linarith only [gl]) (by positivity)) pal
  apply Nat.add_le_add_right
  apply MenuData.extra_le
  rw [finishTime, MenuData.horizon, div_le_iff₀ rp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left pal (by positivity))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [sq_nonneg (z^2),mul_nonneg gp.le (sub_nonneg.mpr gl)]

theorem count_bound {z : ℝ} {d r : ℕ} (zp : 0 < z) (le : z^2 ≤ 1)
    (dp : 0 < d) (pal : (1-Graph.gain z/4)*d ≤ r) :
    ((extra z d r + 1 : ℕ) : ℝ) ≤ 11000000 / (((z^2)^2)*Graph.gain z)^2 :=
  (Nat.cast_le.mpr (extra_le_duration zp le dp pal)).trans (duration_bound zp le)

end
end MultiTotal.Holder
