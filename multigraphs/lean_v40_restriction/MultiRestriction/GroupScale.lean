import MultiTransition.LogPowers

/-! The final group totals and signed discrepancies at large degree. -/

namespace MultiTotal.Restriction

open Filter

theorem group_threshold (μ : ℕ) {η a : ℝ} (mp : 0 < μ) (ap : 0 < a) (small : 4*η ≤ a) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ t m : ℕ, t ≤ d → (d:ℝ)/(2*μ) ≤ m → ∀ u v : ℝ,
      |u+v-t*(1.25*(m:ℝ)/d)| ≤ (d:ℝ)^((4:ℝ)/5) →
      u+v ≤ 1.4*m ∧ (|u-v| ≤ t*(3*a+1/Real.log d+2*η)+(d:ℝ)^((4:ℝ)/5) → |u-v| ≤ 5*a*d) := by
  obtain ⟨A,high⟩ := exists_nat_ge (Real.exp (2/a))
  have pos : 0 < 2*(μ:ℝ) := by positivity
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 1,
    Transition.fixed_cost (by norm_num : (4:ℝ)/5 < 1) pos (by norm_num : (0:ℝ) < 0.15),
    Transition.fixed_cost (by norm_num : (4:ℝ)/5 < 1) (by norm_num : (0:ℝ) < 1) ap]
    with d hd one total signed
  rw [Real.rpow_one] at total
  rw [one_mul,Real.rpow_one] at signed
  intro t m td size u v error
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have tr : (t:ℝ) ≤ d := Nat.cast_le.mpr td
  constructor
  · have err : (d:ℝ)^((4:ℝ)/5) ≤ 0.15*m := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left size (by norm_num : (0:ℝ) ≤ 0.15))
      rw [← mul_div_assoc,le_div_iff₀ pos,mul_comm]
      exact total
    have main : t*(1.25*(m:ℝ)/d) ≤ 1.25*m := by
      rw [← mul_div_assoc,div_le_iff₀ dp,mul_comm (t:ℝ)]
      exact mul_le_mul_of_nonneg_left tr (by positivity)
    linarith only [main,err,(abs_le.mp error).2]
  · intro bound
    have low : 2/a ≤ Real.log d := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log dp]
      exact high.trans (Nat.cast_le.mpr hd)
    have lp := lt_of_lt_of_le (show 0 < 2/a by positivity) low
    have log : 1/Real.log d ≤ a/2 := by
      rw [div_le_iff₀ lp]
      linarith only [(div_le_iff₀ ap).mp low]
    have coeff : 3*a+1/Real.log d+2*η ≤ 4*a := by linarith only [log,small]
    have term := (mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg t)).trans
      (mul_le_mul_of_nonneg_right tr (by positivity))
    linarith only [bound,term,signed]

end MultiTotal.Restriction
