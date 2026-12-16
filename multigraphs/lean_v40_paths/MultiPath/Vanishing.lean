import TotalColoring.RestoreScalePowers

/-! For a fixed number of jumps, one power bound absorbs the reserve
deletion, the mass of missed neighbors and the collision term. -/

namespace MultiTotal.Walk

open Filter Real
noncomputable section

private def stopConstant (γ t z : ℝ) : ℝ :=
  z * (2 * (6400 / (t * γ ^ 2) + 160 / γ) + 2 * 10^8 * (100 / γ)) +
    4 * (100 / γ) * z ^ 2

private theorem log_budget {d : ℝ} (one : 1 ≤ d) :
    (log d)^2 ≤ 16 * d^((4 : ℝ)/5) := by
  have dp := zero_lt_one.trans_le one
  have lg : log d ≤ 4 * d^((1 : ℝ)/4) := by
    rw [Real.rpow_def_of_pos dp]
    linarith only [Real.add_one_le_exp (Real.log d * (1/4))]
  calc
    _ ≤ (4 * d^((1 : ℝ)/4))^2 := pow_le_pow_left₀ (Real.log_nonneg one) lg 2
    _ = 16 * d^((1 : ℝ)/4 + 1/4) := by rw [Real.rpow_add dp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one
      (by norm_num)) (by norm_num)

private theorem stop_bound {γ t n β e d u z l b P : ℝ}
    (gp : 0 < γ) (tp : 0 < t) (np : 0 < n) (bp : 0 < β) (ep : 0 < e)
    (dp : 0 < d) (low : γ*d/5 ≤ u) (zn : 0 ≤ z)
    (one : 1 ≤ P) (logs : l ≤ 16 * P) (miss : b ≤ P)
    (cost : (320 * n / (γ * β)) * P ≤ d) (pay : (stopConstant γ t z / e) * P ≤ d) :
    n * d * (2 * l / u) ≤ β * d / 2 ∧
    z * (2 * (400 * l / (t * γ ^ 2 * d) + 2 * l / u) +
      (2 * 10^8 * b) * (100 / (γ * d))) + 4 * (100 / (γ * d)) * z ^ 2 ≤ e := by
  have pn := zero_le_one.trans one
  have up : 0 < u := lt_of_lt_of_le (by positivity) low
  have fee : 2 * l / u ≤ 160 * P / (γ * d) := by
    rw [div_le_div_iff₀ up (mul_pos gp dp)]
    linarith only [mul_le_mul_of_nonneg_right logs (mul_pos gp dp).le,
      mul_le_mul_of_nonneg_left low pn]
  constructor
  · refine (mul_le_mul_of_nonneg_left fee (mul_pos np dp).le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos gp bp)] at cost
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos gp dp)]
    linarith only [mul_le_mul_of_nonneg_right cost dp.le]
  have δ : 400 * l / (t * γ ^ 2 * d) ≤ 6400 * P / (t * γ ^ 2 * d) :=
    div_le_div_of_nonneg_right (by linarith only [logs]) (by positivity)
  have hits : (2 * 10^8 * b) * (100 / (γ * d)) ≤
      (2 * 10^8 * P) * (100 / (γ * d)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left miss (by norm_num)) (by positivity)
  have repeat_cost : 4 * (100 / (γ * d)) * z ^ 2 ≤ 4 * (100 / (γ * d)) * z ^ 2 * P :=
    le_mul_of_one_le_right (by positivity) one
  calc
    _ ≤ z * (2 * (6400 * P / (t * γ ^ 2 * d) + 160 * P / (γ * d)) +
        (2 * 10^8 * P) * (100 / (γ * d))) + 4 * (100 / (γ * d)) * z ^ 2 * P :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add δ fee) (by norm_num)) hits) zn) repeat_cost
    _ = stopConstant γ t z * P / d := by
      unfold stopConstant
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ep] at pay
      rw [div_le_iff₀ dp, mul_comm e]
      exact pay

theorem stop_vanish {γ t n β e : ℝ} (gp : 0 < γ) (tp : 0 < t) (np : 0 < n)
    (bp : 0 < β) (ep : 0 < e) (m : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ u : ℝ, γ*d/5 ≤ u →
      let p := 100/(γ*d)
      let f := 2*(Real.log d)^2
      let δ := 400*(Real.log d)^2 / (t*γ^2*d) + f / u
      let b := 2*10^8*(d:ℝ)^((1:ℝ)/3)
      n*d*(f/u) ≤ β*d/2 ∧ (m+2:ℝ)*(2*δ+b*p)+4*p*((m:ℝ)+2)^2 ≤ e := by
  let c := max 2 (max (320 * n / (γ * β)) (stopConstant γ t (m+2) / e))
  obtain ⟨D, big⟩ := TotalColoring.Restore.scale_powers c (le_max_left _ _)
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop 1] with d hd h1
  intro u low
  obtain ⟨dp, _, _, _, budget, _⟩ := big d hd
  have one : (1:ℝ) ≤ d := by exact_mod_cast h1
  have power : 1 ≤ (d:ℝ)^((4:ℝ)/5) := Real.one_le_rpow one (by norm_num)
  have miss : (d:ℝ)^((1:ℝ)/3) ≤ (d:ℝ)^((4:ℝ)/5) :=
    Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have bound (a : ℝ) (ha : a ≤ c) : a * (d:ℝ)^((4:ℝ)/5) ≤ d :=
    (mul_le_mul_of_nonneg_right ha (zero_le_one.trans power)).trans budget
  exact stop_bound gp tp np bp ep dp low (show 0 ≤ (m:ℝ)+2 by positivity)
    power (log_budget one) miss (bound _ (le_max_of_le_right (le_max_left _ _)))
      (bound _ (le_max_of_le_right (le_max_right _ _)))

end
end MultiTotal.Walk
