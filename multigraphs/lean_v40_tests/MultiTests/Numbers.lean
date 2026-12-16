import MultiPhysical.Restore
import MultiRegions.Theorem
import MultiRows.Theorem

/-! Scale hypotheses stated before the reserve, the exceptional
tests and the initial painting are chosen. The transition mass
bound in particular uses the guaranteed lower bound on k. -/

namespace MultiTotal.Tests

open Expand Shortcut Walk Finset Graph GroupBalance
open TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open TotalColoring.Extraction TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

structure Costs (N d r μ p j m a : ℕ)
    (θ ξ η₁ t₁ z₀ η b l n₀ k β α ε κ δ τ τ₁ w q z ν σ a₀ t loss₀ L₀ t₀ : ℝ) : Prop where
  rows : Rows.Scale μ N d p θ z₀ ξ η₁ t₁ b l
  cut : Regions.Scale μ N d p j z₀ (20*z₀) n₀ k β α b
  margin : Margins d r (20*z₀) η b
  large : GroupBalance.Scale N d (20*z₀) η b
  big : 1000*μ*(1+L₀)/(20*z₀)^2 ≤ N
  cap : κ*(1/(10*(μ:ℝ))) ≤ 1
  small : 4*b ≤ 8*(1/(10*(μ:ℝ)))*z
  scale : SelectionScale N d m (Walk.flowLength (20*z₀/μ) L₀ a) μ (20*z₀) ε κ δ τ τ₁
    (2048*10^8/L₀) w q z ν
  np : 1 ≤ N
  pal : (1-Graph.gain w/4)*d ≤ r
  rd : r ≤ d
  half : d ≤ 2*r
  stop : StopScale d μ m (20*z₀) l b (neighborsCost d) σ z n₀ k β a₀ t (τ₁/d) τ loss₀
  ep : 0 < ε
  eb : 4*b ≤ ε
  bound : 4*(4*b*d/ε)+Stage.allowance d ≤ κ*(1/(10*(μ:ℝ)))*d
  spare : (μ:ℝ)*(2*b*d) ≤ ε*(4*z₀*d)/2
  lp : 0 < L₀
  hp : 0 < a
  loss : SmallLoss d a (20*z₀) L₀ l (neighborsCost d) μ
  tp : 0 < t₀
  enough : 4/t₀ ≤ n₀
  budget : t₀ + 2*(100/(20*z₀/μ))^2*k + 200*(n₀/(1/(10*(μ:ℝ))))*ε/(20*z₀/μ) ≤ 1/L₀
  length : a = duration (20*z₀/μ) ((t₀*β)^2/(16*n₀))
  sc : ChangesScale m d (20*z₀)

end
end MultiTotal.Tests
