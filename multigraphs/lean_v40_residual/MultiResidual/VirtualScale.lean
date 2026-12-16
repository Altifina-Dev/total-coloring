import MultiResidual.Growth

/-! For a fixed number of classes and fixed positive split parameter,
the recoloring error and the class error together fit the allowance
in the virtual degree estimate. -/

namespace MultiTotal.Residual

open Filter Division

theorem virtual_cost (p : ℕ) {z : ℝ} (zp : 0 < z) :
    ∀ᶠ d : ℕ in atTop, 4*(d:ℝ)^((7:ℝ)/8) + (a₁ p z+5) ≤ z*d/2 := by
  have pos : 0 < z/4 := by positivity
  filter_upwards [linear_budget (a₁ p z+5) pos,
    Transition.fixed_cost (a := 7/8) (b := 1) (C := 4)
      (by norm_num) (by norm_num) pos] with d fixed power
  rw [Real.rpow_one] at power
  linarith only [fixed,power]

end MultiTotal.Residual
