import MultiFixedColor.Scale
import MultiFixedColor.PriceTypes
import MultiResidual.Growth
import MultiTotalNext.SelectedBounds

/-! First choose the extraction size to pay the exclusions.
The remaining lower bounds on the degree are independent of
the palette size and of the extraction size. -/

namespace MultiTotal.FixedColor

open Filter Slots Graph.Selection

private theorem price_bound (N : ℕ) {u : ℝ} (up : 0 < u) :
    ∀ᶠ n : ℕ in atTop, 3*rate N n ≤ u := by
  filter_upwards [eventually_ge_atTop 1,Residual.linear_budget (3*(N:ℝ)) up] with n one budget
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr one
  rw [rate,show 3*((N:ℝ)*(1/n)) = 3*(N:ℝ)/n by ring]
  exact (div_le_iff₀ np).mpr budget

private theorem price_cost (N : ℕ) {t x : ℝ} (tp : 0 < t) (xp : 0 < x) :
    ∀ᶠ n : ℕ in atTop, cost (3*rate N n) t ≤ x := by
  filter_upwards [price_bound N (show 0 < x*t/2 by positivity)] with n pay
  rw [cost,div_le_iff₀ tp]
  linarith only [pay]

theorem row_scales (N : ℕ) {a w t l ρ ν θ θ₂ γ : ℝ}
    (h : OwnerScale a charge w t l) (wp : 0 < w)
    (vn : 0 ≤ ν) (light : 20*ν ≤ l) (close : ρ ≤ l/100) (spread : 100*w ≤ ρ)
    (scale : 2*θ ≤ a) (saving : 100*a ≤ t) (tp : 0 < θ₂) (gp : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ d : ℕ in atTop, ∀ p : ℕ, γ*d ≤ p →
      RowScale d p a w t l ρ ν θ θ₂ (3*rate N n) := by
  have lp := h.lp
  have pos := h.tp
  have rp : 0 < ρ := lt_of_lt_of_le (by positivity) spread
  have cp : 0 < (charge:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 7) charge_large)
  filter_upwards [price_bound N wp,price_cost N pos (show 0 < t/10000 by positivity),
    price_cost N pos (show 0 < ρ/2 by positivity),
    price_cost N pos (show 0 < θ₂*γ/2/(5*(charge:ℝ)) by positivity)]
    with n thin tiny space pay
  have bound := (le_div_iff₀' (by positivity : 0 < 5*(charge:ℝ))).mp pay
  filter_upwards [Residual.linear_budget (6*(charge:ℝ)+5) wp,
    Residual.linear_budget 80 (show 0 < l/8 by positivity),eventually_ge_atTop 1000]
    with d many large big
  intro p size
  refine ⟨h,vn,light,close,spread,thin,by unfold rate; positivity,tiny,space,?_,
    many,large,big,scale,saving⟩
  linarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left size tp.le]

end MultiTotal.FixedColor
