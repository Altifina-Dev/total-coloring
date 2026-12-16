import MultiAttach.Branch
import MultiFinal.StructureScale
import MultiResidual.Growth

/-! One threshold suffices for all admissible late palettes and all
reserve degrees in the prescribed range. The lower bound on k pays
the fixed multiplicity and the losses at the surviving vertices. -/

namespace MultiTotal.Replacement

open Filter

variable {μ N : ℕ} {θ θ₁ γ g η z : ℝ}

theorem numeric_threshold (cost : ℝ) (mp : 1 ≤ μ) (np : 1 ≤ N)
    (gp : 0 < γ) (gl : γ ≤ 1/2) (tp : 0 < θ₁) (tl : θ₁ ≤ 1)
    (eq : θ = θ₁/(10^5*(μ:ℝ))) (gap : 0 < g) (ep : 0 < η) (tiny : η ≤ γ^4/10^12) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ p k : ℕ, Even p → γ*d ≤ p → (p:ℝ) ≤ 2*γ*d →
      γ*d/4-cost ≤ k → Attach.Scale p d θ γ η ∧ FinalStep.Scale μ p d θ θ₁ γ k ∧
      p ≤ N*d ∧ (μ:ℝ) ≤ g*k - 1 - 6*(d:ℝ)^((7:ℝ)/8) := by
  have hm : (1:ℝ) ≤ μ := by exact_mod_cast mp
  have pos : (0:ℝ) < μ := Nat.cast_pos.mpr mp
  have th : 0 < θ := by rw [eq]; positivity
  have small : θ ≤ 1/200 := by
    rw [eq]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [tl,hm]
  have pay : 0 < g*γ/10 := by positivity
  apply eventually_atTop.mp
  filter_upwards [Residual.linear_budget 200200 gp,Residual.linear_budget 4 (mul_pos th gp),
    Residual.linear_budget cost (ε := γ/20) (by positivity),
    Residual.linear_budget ((μ:ℝ)+1) pay,
    Transition.fixed_cost (a := 7/8) (b := 1) (C := 6)
      (by norm_num) (by norm_num) pay] with d large base err fixed loss
  intro p k even low high reserve
  have room : 4 ≤ θ*p := by
    rw [mul_assoc] at base
    exact base.trans (mul_le_mul_of_nonneg_left low th.le)
  have dl : γ*d/5 ≤ (k:ℝ) := by linarith only [err,reserve]
  refine ⟨⟨even,th,small,room,gp,by linarith only [gl],ep.le,tiny,large,low⟩,
    FinalStep.Scale.of_bounds mp tp tl eq room high dl,?_,?_⟩
  · have le : 2*γ ≤ (N:ℝ) := by
      linarith only [gl,show (1:ℝ) ≤ N by exact_mod_cast np]
    exact_mod_cast high.trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg d))
  · rw [Real.rpow_one] at loss
    linarith only [fixed,loss,mul_le_mul_of_nonneg_left dl gap.le]

theorem numeric_near (mp : 1 ≤ μ) (np : 1 ≤ N)
    (gp : 0 < 20*z) (gl : 20*z ≤ 1/2) (tp : 0 < θ₁) (tl : θ₁ ≤ 1)
    (eq : θ = θ₁/(10^5*(μ:ℝ))) (gap : 0 < g) (ep : 0 < η) (tiny : η ≤ (20*z)^4/10^12) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ p k : ℕ, Even p → 20*z*d ≤ p → (p:ℝ) ≤ 2*(20*z)*d →
      |(k:ℝ)-5*z*d| ≤ 1 → Attach.Scale p d θ (20*z) η ∧ FinalStep.Scale μ p d θ θ₁ (20*z) k ∧
      p ≤ N*d ∧ (μ:ℝ) ≤ g*k - 1 - 6*(d:ℝ)^((7:ℝ)/8) := by
  obtain ⟨d₀,run⟩ := numeric_threshold 1 mp np gp gl tp tl eq gap ep tiny
  refine ⟨d₀,?_⟩
  intro d hd p k even low high near
  exact run d hd p k even low high (by linarith only [(abs_le.mp near).1])

end MultiTotal.Replacement
