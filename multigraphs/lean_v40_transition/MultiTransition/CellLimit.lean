import MultiRestore.Rates

/-! Any fixed multiple of the division error is negligible on the
scale of the restored degree. The same calculation pays the point
charge even with its additive rounding constant. -/

namespace MultiTotal.Transition

open Filter TotalColoring.Split

theorem fixed_error (c : ℝ) (cn : 0 ≤ c) :
    ∀ᶠ d : ℕ in atTop, c * err d ≤ (d:ℝ)^(-(1:ℝ)/9)*d := by
  obtain ⟨A,high⟩ := exists_nat_ge (c^8)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 1] with d hd one
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have low := Real.rpow_le_rpow (by positivity)
    (high.trans (Nat.cast_le.mpr hd)) (by norm_num : (0:ℝ) ≤ 1/8)
  rw [← Real.rpow_natCast_mul cn] at low
  norm_num at low
  calc
    _ ≤ (d:ℝ)^((1:ℝ)/8) * err d :=
      mul_le_mul_of_nonneg_right low (Real.rpow_nonneg pos.le _)
    _ = (d:ℝ)^((1:ℝ)/8+3/4) := by rw [err,Real.rpow_add pos]
    _ ≤ (d:ℝ)^(-(1:ℝ)/9+1) :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr one) (by norm_num)
    _ = _ := by rw [Real.rpow_add pos,Real.rpow_one]

theorem scale_cost {d t : ℕ} {a u δ : ℝ} (dp : 0 < d) (pos : 0 < δ)
    (room : δ*d/3 ≤ (t:ℝ)) (un : 0 ≤ u) (cost : 3*a/δ ≤ u*d) : a/t ≤ u := by
  have tp := (show 0 < δ*d/3 by positivity).trans_le room
  apply (div_le_iff₀ tp).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left room un)
  linarith only [(div_le_iff₀ pos).mp cost]

theorem point_price {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℕ, δ*d/3 ≤ (t:ℝ) →
      (22*err d+2)/t ≤ (d:ℝ)^(-(1:ℝ)/9) := by
  filter_upwards [fixed_error (72/δ) (by positivity),eventually_ge_atTop 1] with d point one
  intro t room
  apply scale_cost (show 0 < d from one) dp room (by positivity)
  refine le_trans ?_ point
  have big : 1 ≤ err d := Real.one_le_rpow (Nat.one_le_cast.mpr one) (by norm_num)
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right dp]
  linarith only [big]

end MultiTotal.Transition
