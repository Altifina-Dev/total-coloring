import MultiResidual.GrowthStop

/-! The two small coefficients A and k can be fixed independently
of β. Only the stopping probability and length need the value of β. -/

namespace MultiTotal.Residual

open Filter Shortcut

private theorem stopping_tail {σ z H τ : ℝ} {m : ℕ}
    (sp : 0 < σ) (sl : σ ≤ 1) (zp : 0 < z) (zl : z ≤ 1)
    (lo : H ≤ σ*m) (tail : Real.exp (-(H*z)) ≤ τ/4) :
    (1-σ*z)^(m+2) ≤ τ/4 := by
  have pos : 0 ≤ 1-σ*z :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right sl zp.le).trans (by rwa [one_mul]))
  have ex : 1-σ*z ≤ Real.exp (-(σ*z)) := by
    linarith only [Real.add_one_le_exp (-(σ*z))]
  refine (pow_le_pow_left₀ pos ex (m+2)).trans (le_trans ?_ tail)
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_add,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right lo zp.le,mul_pos sp zp]

theorem stopping_time {z τ : ℝ} (zp : 0 < z) (tp : 0 < τ) :
    ∃ H : ℝ, 0 < H ∧ Real.exp (-(H*z)) ≤ τ/4 := by
  refine ⟨4/τ/z,by positivity,?_⟩
  rw [div_mul_cancel₀ _ zp.ne',Real.exp_neg,← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4/τ)) tp.le
  rw [mul_add,mul_div_cancel₀ _ tp.ne'] at h
  linarith only [h,tp]

private theorem choose_length {H z τ T p : ℝ}
    (hp : 0 < H) (zp : 0 < z) (zl : z ≤ 1) (tp : 0 < τ) (pos : 0 < T)
    (pp : 0 < p) (tail : Real.exp (-(H*z)) ≤ τ/4) :
    ∃ (m : ℕ) (σ : ℝ), 0 < σ ∧ σ ≤ 1 ∧ σ*m ≤ H+1 ∧
      10*σ*p ≤ T*τ ∧ 2*σ+(1-σ*z)^(m+2)+τ/4 < τ := by
  let σ := min 1 (min (τ/8) (T*τ/(10*p)))
  have sp : 0 < σ := by unfold σ; positivity
  have sl : σ ≤ 1 := min_le_left _ _
  have half : σ ≤ τ/8 := (min_le_right _ _).trans (min_le_left _ _)
  have cost : σ ≤ T*τ/(10*p) := (min_le_right _ _).trans (min_le_right _ _)
  let m := ⌈H/σ⌉₊
  have lo : H ≤ σ*m := (div_le_iff₀' sp).mp (Nat.le_ceil _)
  have hi : (m:ℝ) < H/σ+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨m,σ,sp,sl,?_,?_,?_⟩
  · have h := mul_lt_mul_of_pos_right hi sp
    rw [add_mul,div_mul_cancel₀ _ sp.ne'] at h
    linarith only [sl,h]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 10*p)).mp cost]
  · linarith only [half,stopping_tail sp sl zp zl lo tail,tp]

theorem stopping_threshold {μ : ℕ} {γ b z n k β A τ₁ τ H : ℝ}
    (mp : 0 < μ) (gp : 0 < γ) (tiny : 2*b ≤ 1/(10*(μ:ℝ)))
    (zp : 0 < z) (zl : z ≤ 1) (tp : 0 < τ)
    (hp : 0 < H) (tail : Real.exp (-(H*z)) ≤ τ/4)
    (ap : 0 < A) (np : 0 < n) (bp : 0 < β) (kp : 0 ≤ k)
    (scale : 4/A ≤ n) (base : 10*(H+1)*A ≤ τ₁)
    (budget : 10*(H+1)*k*(100*(μ:ℝ)/γ) ≤ τ) :
    ∃ (m : ℕ) (σ : ℝ), ∀ᶠ d : ℕ in atTop,
      StopScale d μ m γ ((Real.log d)^4) b (neighborsCost d) σ z n k β
        (A/d) (((A*β)^2/(16*n))/d) (τ₁/d) τ (τ/4) ∧ ChangesScale m d γ := by
  let T := (A*β)^2/(16*n)
  let p := 100*(μ:ℝ)/γ
  have pos : 0 < T := by unfold T; positivity
  have pp : 0 < p := by unfold p; positivity
  obtain ⟨m,σ,sp,sl,cap,first,last⟩ := choose_length hp zp zl tp pos pp tail
  have ss : 2 ≤ A*n := by linarith only [(div_le_iff₀' ap).mp scale]
  have lt : n*(4*T) < (A*β)^2 := by
    have eq : n*(4*T) = (A*β)^2/4 := by unfold T; field_simp; norm_num
    rw [eq]
    linarith only [show 0 < (A*β)^2 by positivity]
  have nonneg : 0 ≤ τ₁ := (show 0 ≤ 10*(H+1)*A by positivity).trans base
  have cost : 5*σ*m*(2*A) ≤ τ₁ := by
    linarith only [mul_le_mul_of_nonneg_right cap ap.le,base]
  have total : 5*(σ*p+T*σ*m*k*p) ≤ 4*T*(τ/4) := by
    have bound : 10*(H+1)*k*p ≤ τ := budget
    linarith only [first,mul_le_mul_of_nonneg_right cap
      (show 0 ≤ T*k*p by positivity),mul_le_mul_of_nonneg_left bound pos.le]
  exact ⟨m,σ,(stop_scale (γ := γ) mp tiny sp sl zp.le zl ap np bp kp ss pos lt nonneg cost total last).and
    (changes_scale m gp)⟩

end MultiTotal.Residual
