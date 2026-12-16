import MultiResidual.ChoosePrepare
import MultiResidual.GrowthCosts
import MultiTotalNext.SelectedBounds
import TotalColoring.HostPadding

/-! The extraction size and degree have separate thresholds.
The same dyadic late palette works with the initial matching
construction and the two walk selections. -/

namespace MultiTotal.Residual

open Filter

theorem reserve_choice {μ : ℕ} {w c : ℝ} (mp : 0 < μ) (wp : 0 < w) (cp : 0 < c) :
    ∃ z₀ : ℝ, 0 < z₀ ∧ z₀ < c ∧ 40*z₀ ≤ Graph.gain w/4 ∧ 2*z₀ < 3/(32*(μ:ℝ)) := by
  let z₀ := min (c/2) (min (Graph.gain w/160) (3/(32*(μ:ℝ))/4))
  have gp : 0 < Graph.gain w := by unfold Graph.gain; positivity
  have limits : z₀ ≤ c/2 ∧ z₀ ≤ Graph.gain w/160 ∧ z₀ ≤ 3/(32*(μ:ℝ))/4 := by
    rw [← le_min_iff,← le_min_iff]
  exact ⟨z₀,by unfold z₀; positivity,by linarith only [limits.1,cp],
    by linarith only [limits.2.1],
    by linarith only [limits.2.2,show 0 < 3/(32*(μ:ℝ)) by positivity]⟩

variable {N μ j : ℕ} {θ ξ η z₀ b n k α ε κ δ τ τ₁ w q z ν L A H : ℝ}
    (h : Prepared N μ j θ ξ η z₀ b n k α ε κ δ τ τ₁ w q z ν L A H)

include h in
theorem Prepared.rates :
    ∀ᶠ t : ℕ in atTop, 3*Graph.Selection.rate N t ≤ η ∧ 3*Graph.Selection.rate N t ≤ 100*w := by
  have wp := h.costs.menu.wp
  have ep : 0 < min η (100*w) := lt_min h.ep (by positivity)
  filter_upwards [eventually_ge_atTop 1,linear_budget (3*(N:ℝ)) ep] with t one budget
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr one
  rw [← le_min_iff,Graph.Selection.rate,show 3*((N:ℝ)*(1/t)) = 3*(N:ℝ)/t by ring]
  exact (div_le_iff₀ tp).mpr budget

set_option maxHeartbeats 1300000 in
include h in
theorem Prepared.threshold (f u l : ℕ) (lp : 1 ≤ l) :
    ∃ (m a : ℕ) (σ : ℝ), ∀ᶠ d : ℕ in atTop,
      Inputs.Scale f u μ N j d (α/8) b η θ z₀ α ∧ TotalColoring.Host.Ready N d ∧
      100*μ ≤ d ∧ 1 ≤ Real.sqrt η*d ∧
      ∃ (r p i : ℕ), r+p = d+2 ∧ p = 2^(i+l) ∧ 2 ≤ p ∧
        20*z₀*d ≤ (p:ℝ) ∧ (p:ℝ) < 2*(20*z₀)*d ∧ (p:ℝ) ≤ d/100 ∧
        (r:ℝ) ≤ (1-20*z₀)*d+2 ∧
        Tests.Costs N d r μ f j m a θ ξ η (d*(Real.log d)^3) z₀ η b ((Real.log d)^4)
          n k (k*α/(1000*(μ:ℝ))) α ε κ δ τ τ₁ w q z ν σ (A/d)
          (((A*(k*α/(1000*(μ:ℝ))))^2/(16*n))/d) (τ/4) L A := by
  obtain ⟨m,a,σ,walk⟩ := h.costs.dyadic f l lp h.wide
  obtain ⟨D,large⟩ := Inputs.threshold f u h.host h.tp (by linarith only [h.costs.ztop])
    h.allowance h.drift h.many h.area h.ep h.costs.bp h.gap
  obtain ⟨R,ready⟩ := TotalColoring.Host.eventually_ready (Nat.one_le_cast.mpr h.costs.np)
  refine ⟨m,a,σ,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop R,eventually_ge_atTop (100*μ),
    linear_budget 1 (Real.sqrt_pos.mpr h.ep),walk] with d hd hr big root chosen
  exact ⟨large d hd,ready d hr,big,root,chosen⟩

end MultiTotal.Residual
