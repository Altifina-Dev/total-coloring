import MultiTransition.UnitCost

/-! Uniform power bounds for the final restriction to one copy. -/

namespace MultiTotal.Projection

open Real Filter Division Transition TotalColoring.Split

structure PriceScale (d N μ s : ℕ) (δ : ℝ) : Prop where
  degree : 0 < (d:ℝ)
  one : 1 ≤ err d
  sum : (34+350/δ)*s*err d ≤ (d:ℝ)^((4:ℝ)/5)
  coeff : 51*(N:ℝ)*((μ:ℝ)+1)*s*err d ≤ d
  root : (d:ℝ)^((4:ℝ)/5) ≤ (d:ℝ)^((7:ℝ)/8)
  remain : 2003*(N:ℝ)*(d:ℝ)^((7:ℝ)/8) ≤ d

private theorem stage_price {C b : ℝ} (cp : 0 < C) (hb : (3:ℝ)/4 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, s ≤ 2*stageCount d+1 → C*s*err d ≤ (d:ℝ)^b := by
  filter_upwards [stage_terms,log_cost 6 hb (show 0 < C*5 by positivity)
    (show (0:ℝ) < 1 by norm_num)] with d terms cost
  intro s hs
  have limit : (s:ℝ) ≤ 5*(log d)^6 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hs
    push_cast at h
    linarith only [h,terms.2.2.1,terms.2.2.2]
  rw [one_mul,mul_assoc C] at cost
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left limit cp.le)
    (zero_le_one.trans terms.1)).trans cost

theorem price_scale (N μ : ℕ) {δ : ℝ} (np : 0 < N) (dp : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, s ≤ 2*stageCount d+1 → PriceScale d N μ s δ := by
  filter_upwards [eventually_ge_atTop 1,stage_terms,
    stage_price (show 0 < 34+350/δ by positivity) (by norm_num : (3:ℝ)/4 < 4/5),
    stage_price (show 0 < 51*(N:ℝ)*((μ:ℝ)+1) by positivity) (by norm_num : (3:ℝ)/4 < 1),
    fixed_cost (by norm_num : (7:ℝ)/8 < 1) (show 0 < 2003*(N:ℝ) by positivity)
      (show (0:ℝ) < 1 by norm_num)] with d one terms small coef root
  intro s hs
  have hc := coef s hs
  rw [Real.rpow_one] at hc
  rw [Real.rpow_one,one_mul] at root
  exact ⟨Nat.cast_pos.mpr one,terms.1,small s hs,hc,
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr one) (by norm_num),root⟩

end MultiTotal.Projection
