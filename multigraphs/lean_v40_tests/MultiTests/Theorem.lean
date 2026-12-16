import MultiTests.Host

/-! Proposition 14.7 on the fixed-multiplicity extraction.
The reserve and the initial union are constructed by Proposition
14.3. All quantitative hypotheses precede these choices. -/

namespace MultiTotal.Graph.Extraction

open Accounting Finset Division Division.Frame Prepare Inputs Selection TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableEq V] [DecidableEq E] [DecidableRel G.underlying.Adj]
    {N d n m μ j e r m₁ a : ℕ} {α : ℕ → ℝ} {β γ w c₀ θ η τ₀ g b z₀ : ℝ}
    {ξ t₁ l n₀ β₁ ε κ δ τ τ₁ q z ν σ a₀ t loss₀ L₀ t₀ : ℝ}
    (X : G.Extraction d n N m α w c₀ β γ) (L : X.later.Tests)

local notation "Z₀" => X.later.absorb L

set_option maxHeartbeats 4800000 in
theorem proposition_14_7
    (c : Cutoffs N n) (parts : X.later.FixedPartBounds c L c₀ (fixedScale μ))
    (p₀ : Parameters μ N j g (3*b) η θ z₀ β γ)
    (np : 8 ≤ N)
    (scale : Scale (⌈400/τ₀⌉₊+8) (exponent e j) μ N j d g b η θ z₀ β)
    (degree : G.delta = d) (reg : ∀ x, G.deg x = d) (odd : G.OddCuts)
    (mult : G.mu ≤ μ) (ready : Ready N d)
    (big : 100*μ ≤ d)
    (small : c₀ ≤ 1/(100*μ:ℝ)) (tiny : 2*c.θ ≤ 1/(100*μ:ℝ))
    (hp : 0 < τ₀) (target : (r:ℝ) ≤ (1-20*z₀)*d+2)
    (rate_bound : 3*rate N n ≤ η) (contacts : 3*rate N n ≤ 100*w)
    (hr : 100*w ≤ 1) (ha : c₀ ≤ 1/10000) (tc : c.θ ≤ θ)
    (init : c₀ ≤ ξ) (later : 2*c.θ ≤ ξ)
    (tp : 0 < θ) (tl : θ ≤ 1) (ep : 0 < η) (el : η ≤ 1)
    (large : 1 ≤ Real.sqrt η*d) (room : 10^5*(μ:ℝ)*Real.sqrt η/θ ≤ b)
    (s : Tests.Costs N d r μ (⌈400/τ₀⌉₊+8) j m₁ a θ ξ η t₁ z₀ η b l n₀ γ β₁ β
      ε κ δ τ τ₁ w q z ν σ a₀ t loss₀ L₀ t₀) :
    ∃ Z : X.Host L μ j g (3*b) θ η τ₀,
      Z.built.setup.ExactLabels ∧ Tests.Outcome Z.built.setup ((Z₀).exterior G d) ((Z₀).targets G d X.A)
      r j z₀ η b κ δ q w ν := by
  obtain ⟨Z,h,p⟩ := X.proposition_14_3 L c parts r p₀ np tp rate_bound scale degree reg
    odd mult ready big hr ha small tiny tc hp target
  exact ⟨Z,h,X.early_on_host L Z h p reg ready c parts rate_bound contacts hr ha tc
    init later tp tl ep el large room s⟩

end
end MultiTotal.Graph.Extraction
