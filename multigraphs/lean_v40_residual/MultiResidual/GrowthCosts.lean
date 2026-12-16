import MultiResidual.GrowthChoice
import MultiResidual.GrowthParams
import MultiResidual.GrowthRegions
import MultiTests.Numbers
import TotalColoring.FlowPaletteDyadic

/-! All numerical tests for Proposition 14.7 at one degree threshold.
The stopping length and probability are fixed independently of d,
the graph and the number of early colors. -/

namespace MultiTotal.Residual

open Filter Shortcut

variable {N μ j : ℕ} {θ ξ η z₀ b n k β α ε κ δ τ τ₁ w q z ν L A H : ℝ}
    (s : CostBounds N μ j θ ξ η z₀ b n k β α ε κ δ τ τ₁ w q z ν L A H)

include s in
theorem CostBounds.balance :
    ∀ᶠ d : ℕ in atTop, GroupBalance.Scale N d (20*z₀) η b := by
  have large : 1 ≤ (μ:ℝ) := Nat.one_le_cast.mpr s.mp
  have low : 1/(10*(μ:ℝ)) ≤ 1/10 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [large])
  have tiny : 4*η/(20*z₀) < 1/4 := by linarith only [s.gain,s.rep,low]
  have small : 5*b < 1/2 := by linarith only [s.rep,low]
  exact eventually_atTop.2 (GroupBalance.scale N _ _ _ tiny small)

set_option maxHeartbeats 1400000 in
include s in
theorem CostBounds.threshold (p : ℕ) :
    ∃ (m a : ℕ) (σ : ℝ), ∀ᶠ d : ℕ in atTop,
      ∀ r : ℕ, (1-Graph.gain w/4)*d ≤ (r:ℝ) → r ≤ d → d ≤ 2*r →
        Tests.Costs N d r μ p j m a θ ξ η (d*(Real.log d)^3) z₀ η b ((Real.log d)^4)
          n k β α ε κ δ τ τ₁ w q z ν σ (A/d) (((A*β)^2/(16*n))/d) (τ/4) L A := by
  have gp : 0 < 20*z₀ := mul_pos (by norm_num) s.zp
  obtain ⟨m,σ,stop⟩ := stopping_threshold s.mp gp s.rep s.stop s.top s.target.pos s.hp
    s.tail s.ap s.area s.beta s.kp s.enough s.base s.stopCost
  let a := Walk.duration (20*z₀/μ) ((A*β)^2/(16*n))
  have ha : 0 < a := by unfold a Walk.duration; omega
  have top : 20*z₀ ≤ 1 := by linarith only [s.ztop]
  have en : η ≤ 0.8*(1/(10*(μ:ℝ))) := by linarith only [s.mass,s.en,s.rep]
  have eb : η ≤ b := by linarith only [s.mass,s.en]
  refine ⟨m,a,σ,?_⟩
  filter_upwards [rows_scale N p s.mp s.zp top s.bp en s.en eb s.grouped s.paired,
    region_scale p s.mp s.np s.beta s.alpha s.zp gp s.area s.bp.le s.rep s.param s.tiny
      s.first s.second s.fourth s.few, margins s.bp s.en s.gain s.mass, s.balance,
    s.selection m a ha, stop, allowance s.bound, small_loss a μ (20*z₀) L]
    with d rows cut margin large schedule stopping bound loss
  intro r pal rd half
  refine ⟨rows,cut,margin r half,large,s.big,s.cap,s.small,schedule,s.np,pal,rd,half,
    stopping.1,s.ep,s.eb,bound,?_,s.lp,ha,loss,s.ap,s.enough,s.budget,rfl,stopping.2⟩
  linarith only [mul_le_mul_of_nonneg_right s.spare (Nat.cast_nonneg (α := ℝ) d)]

include s in
theorem CostBounds.chosen (p : ℕ) :
    ∃ (m a : ℕ) (σ : ℝ), ∀ᶠ d : ℕ in atTop,
      let r := ⌈(1-20*z₀)*d⌉₊
      (r:ℝ) ≤ (1-20*z₀)*d+2 ∧
        Tests.Costs N d r μ p j m a θ ξ η (d*(Real.log d)^3) z₀ η b ((Real.log d)^4)
          n k β α ε κ δ τ τ₁ w q z ν σ (A/d) (((A*β)^2/(16*n))/d) (τ/4) L A := by
  obtain ⟨m,a,σ,common⟩ := s.threshold p
  refine ⟨m,a,σ,?_⟩
  filter_upwards [common] with d hd
  obtain ⟨pal,rd,half,target⟩ := s.palette_size d
  exact ⟨target,hd _ pal rd half⟩

include s in
theorem CostBounds.dyadic (f l : ℕ) (lp : 1 ≤ l) (wide : 40*z₀ ≤ Graph.gain w/4) :
    ∃ (m a : ℕ) (σ : ℝ), ∀ᶠ d : ℕ in atTop,
      ∃ (r p u : ℕ), r+p = d+2 ∧ p = 2^(u+l) ∧ 2 ≤ p ∧
        20*z₀*d ≤ (p:ℝ) ∧ (p:ℝ) < 2*(20*z₀)*d ∧ (p:ℝ) ≤ d/100 ∧
        (r:ℝ) ≤ (1-20*z₀)*d+2 ∧
        Tests.Costs N d r μ f j m a θ ξ η (d*(Real.log d)^3) z₀ η b ((Real.log d)^4)
          n k β α ε κ δ τ τ₁ w q z ν σ (A/d) (((A*β)^2/(16*n))/d) (τ/4) L A := by
  obtain ⟨m,a,σ,common⟩ := s.threshold f
  have gp : 0 < 20*z₀ := mul_pos (by norm_num) s.zp
  obtain ⟨D,choose⟩ := TotalColoring.Flow.palette_power gp l lp
  have small : Graph.gain w ≤ 1/100 := by
    unfold Graph.gain
    linarith only [s.menu.small]
  refine ⟨m,a,σ,?_⟩
  filter_upwards [common,eventually_ge_atTop D] with d hd hd'
  obtain ⟨p,u,power,two,low,high⟩ := choose d hd'
  have dn := Nat.cast_nonneg (α := ℝ) d
  have cap : (p:ℝ) ≤ Graph.gain w/4*d := by
    linarith only [high,mul_le_mul_of_nonneg_right wide dn]
  have limit : (p:ℝ) ≤ d/100 := by
    linarith only [cap,mul_le_mul_of_nonneg_right small dn,dn]
  have count : 100*p ≤ d := by
    exact_mod_cast (show 100*(p:ℝ) ≤ d by linarith only [limit])
  let r := d+2-p
  have total : r+p = d+2 := by omega
  have sum : (r:ℝ)+p = d+2 := by exact_mod_cast total
  refine ⟨r,p,u,total,power,two,low,high,limit,?_,hd r ?_ (by omega) (by omega)⟩
  · linarith only [sum,low]
  · linarith only [sum,cap]

end MultiTotal.Residual
