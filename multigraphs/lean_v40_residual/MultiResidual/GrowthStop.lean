import MultiResidual.Growth
import MultiShortcut.SystemData
import MultiEarly.Growth

/-! Scale the three walk thresholds by the degree. The uniform bounds
on row loss allow the stopping length to be fixed before the degree. -/

namespace MultiTotal.Residual

open Filter Shortcut

theorem stop_scale {μ m : ℕ} {γ b σ z n k β A T τ₁ τ loss : ℝ}
    (mp : 0 < μ) (tiny : 2*b ≤ 1/(10*(μ:ℝ)))
    (sp : 0 < σ) (sl : σ ≤ 1) (zn : 0 ≤ z) (zl : z ≤ 1)
    (ap : 0 < A) (np : 0 < n) (bp : 0 < β) (kp : 0 ≤ k)
    (scale : 2 ≤ A*n) (tp : 0 < T) (ls : n*(4*T) < (A*β)^2)
    (cap : 0 ≤ τ₁) (base : 5*σ*m*(2*A) ≤ τ₁)
    (budget : let p := 100*(μ:ℝ)/γ
              5*(σ*p + T*σ*m*k*p) ≤ 4*T*loss)
    (error : 2*σ + (1-σ*z)^(m+2) + loss < τ) :
    ∀ᶠ d : ℕ in atTop,
      StopScale d μ m γ ((Real.log d)^4) b (neighborsCost d) σ z n k β
        (A/d) (T/d) (τ₁/d) τ loss := by
  filter_upwards [eventually_ge_atTop 1,
    linear_budget 1 (ε := 1/(10*(μ:ℝ))) (by positivity),
    walk_loss μ γ ((m:ℝ)+2) (sub_pos.mpr error)] with d one room tail
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  refine ⟨tiny,room,?_,sp,sl,zn,zl,div_pos ap dp,np,bp,kp,?_,div_pos tp dp,?_,
    div_nonneg cap dp.le,?_,?_,?_⟩
  · unfold neighborsCost
    positivity
  · rwa [mul_comm n,← mul_assoc,div_mul_cancel₀ _ dp.ne']
  · rw [show n*d*(4*(T/d)) = n*(4*T) by field_simp,
        show A/d*(β*d) = A*β by field_simp]
    exact ls
  · calc
      _ = 5*σ*m*(2*A)/d := by ring
      _ ≤ _ := div_le_div_of_nonneg_right base dp.le
  · dsimp only
    rw [← div_div _ γ]
    calc
      _ = 5*(σ*(100*(μ:ℝ)/γ) + T*σ*m*k*(100*(μ:ℝ)/γ))/d := by
        generalize 100*(μ:ℝ)/γ = p
        field_simp
      _ ≤ 4*T*loss/d := div_le_div_of_nonneg_right budget dp.le
      _ = _ := by ring
  · dsimp only at tail ⊢
    linarith only [tail]

end MultiTotal.Residual
