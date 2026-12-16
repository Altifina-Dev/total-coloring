import MultiResidual.Growth

/-! A heavy contact class retains enough incidences both for
the boundary test and for the later exchanges. -/

namespace MultiTotal.Contacts

open Filter Division

theorem contact_lower {t γ d p k b a loss y w : ℝ} (tp : 0 < t)
    (dp : 0 < d) (kn : 0 ≤ k) (near : γ*d/4 - 1 ≤ k)
    (large : 2*t*d ≤ b) (size : p ≤ 2*γ*d)
    (cost : 2*t+a+loss ≤ t*γ*d/10) (classBound : k/d*b-a ≤ w)
    (retain : w ≤ y+loss) : t*p/5 ≤ y := by
  have step := mul_le_mul_of_nonneg_left large (div_nonneg kn dp.le)
  rw [mul_left_comm,div_mul_cancel₀ _ dp.ne'] at step
  linarith only [step,mul_le_mul_of_nonneg_left near tp.le,
    mul_le_mul_of_nonneg_left size tp.le,cost,classBound,retain]

theorem contact_scale (p : ℕ) {t z : ℝ} (tp : 0 < t) (zp : 0 < z) :
    ∀ᶠ d : ℕ in atTop, 2*t+(a₁ p z+5) + 2*(d:ℝ)^((7:ℝ)/8) ≤ t*(20*z)*d/10 := by
  have pos : 0 < t*(20*z)/20 := by positivity
  filter_upwards [Residual.linear_budget (2*t+(a₁ p z+5)) pos,
    Transition.fixed_cost (a := 7/8) (b := 1) (C := 2)
      (by norm_num) (by norm_num) pos] with d fixed power
  rw [Real.rpow_one] at power
  linarith only [fixed,power]

end MultiTotal.Contacts
