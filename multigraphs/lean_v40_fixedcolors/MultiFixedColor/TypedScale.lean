import MultiResidual.Growth

/-! A common degree threshold for the finitely many types.
The squared restriction on the type density pays both the
representative bound and the mean of either palette. -/

namespace MultiTotal.FixedColor

open Filter

structure TypedScale (N μ d : ℕ) (θ γ a q : ℝ) : Prop where
  mp : 1 ≤ μ
  tp : 0 < θ
  tl : θ ≤ 1
  ap : 0 < a
  al : a ≤ 1
  qp : 0 < q
  large : 1 ≤ Real.sqrt a * d
  room : 10^5*(μ:ℝ)*(N+2)*Real.sqrt a/θ ≤ q/10
  mean : ((N:ℝ)+2)*a ≤ γ*q/20
  tail : 3*(d:ℝ)^((7:ℝ)/8) + 3 ≤ q/2*d

theorem typed_scale {N μ : ℕ} {θ γ a q : ℝ} (mp : 1 ≤ μ)
    (tp : 0 < θ) (tg : θ ≤ γ) (gl : γ ≤ 1) (ap : 0 < a) (al : a ≤ 1) (qp : 0 < q)
    (cost : 10^12*(μ:ℝ)^2*(N+2)^2*a ≤ θ^2*q^2) :
    ∀ᶠ d : ℕ in atTop, TypedScale N μ d θ γ a q := by
  have sq : (10^6*(μ:ℝ)*(N+2)*Real.sqrt a)^2 ≤ (θ*q)^2 := by
    rw [mul_pow,Real.sq_sqrt ap.le]
    refine le_trans (le_of_eq ?_) (cost.trans_eq (mul_pow θ q 2).symm)
    ring
  have le : 10^6*(μ:ℝ)*(N+2)*Real.sqrt a ≤ θ*q :=
    le_of_sq_le_sq sq (by positivity)
  have room : 10^5*(μ:ℝ)*(N+2)*Real.sqrt a/θ ≤ q/10 := by
    rw [div_le_iff₀ tp]
    linarith only [le]
  have aa : a ≤ Real.sqrt a := Real.le_sqrt_of_sq_le (by
    rw [pow_two]; exact mul_le_of_le_one_right ap.le al)
  have mean : ((N:ℝ)+2)*a ≤ γ*q/20 := by
    have low := le_mul_of_one_le_left
      (show 0 ≤ ((N:ℝ)+2)*Real.sqrt a by positivity) (show (1:ℝ) ≤ μ by exact_mod_cast mp)
    linarith only [le,low,mul_le_mul_of_nonneg_left aa (show 0 ≤ (N:ℝ)+2 by positivity),
      mul_le_mul_of_nonneg_right tg qp.le,mul_pos tp qp]
  have ep : 0 < q/4 := by positivity
  filter_upwards [Residual.linear_budget 1 (Real.sqrt_pos.mpr ap),
    Residual.linear_budget 3 ep,Transition.fixed_cost (a := 7/8) (b := 1) (C := 3)
      (by norm_num) (by norm_num) ep] with d large const err
  rw [Real.rpow_one] at err
  exact ⟨mp,tp,tg.trans gl,ap,al,qp,large,room,mean,by linarith only [const,err]⟩

theorem typed_scales {N μ : ℕ} {θ γ : ℝ} {α q : ℕ → ℝ} (mp : 1 ≤ μ)
    (tp : 0 < θ) (tg : θ ≤ γ) (gl : γ ≤ 1)
    (ap : ∀ j, 3 ≤ j → 0 < α j) (al : ∀ j, 3 ≤ j → α j ≤ 1) (qp : ∀ j, 3 ≤ j → 0 < q j)
    (cost : ∀ j, 3 ≤ j → 10^12*(μ:ℝ)^2*(N+2)^2*α j ≤ θ^2*(q j)^2) (m : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ j, 3 ≤ j → j ≤ m → TypedScale N μ d θ γ (α j) (q j) := by
  induction m with
  | zero => exact Eventually.of_forall fun _ _ lo hi => by omega
  | succ m ih =>
    by_cases h : 3 ≤ m+1
    · filter_upwards [ih,typed_scale mp tp tg gl (ap _ h) (al _ h) (qp _ h) (cost _ h)]
        with d prior nextScale
      intro j lo hi
      rcases hi.eq_or_lt with eq | lt
      · exact eq.symm ▸ nextScale
      exact prior j lo (by omega)
    exact Eventually.of_forall fun _ _ lo hi => by omega

end MultiTotal.FixedColor
