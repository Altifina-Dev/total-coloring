import MultiResidual.Late
import MultiResidual.ChooseThreshold
import MultiResidual.VirtualScale
import MultiTests.Theorem

/-! A common degree threshold for the early matchings
and the estimates on the remaining graph. -/

namespace MultiTotal.Residual

open Filter Accounting Division Division.Frame Prepare Graph Graph.Selection Inputs TotalColoring.Host
open scoped Classical
noncomputable section

variable {N μ j n : ℕ} {θ ξ η z₀ b n₀ k β ε κ δ τ τ₁ w q z ν L₀ A H τ₀ c₀ : ℝ}
    (h : Prepared N μ j θ ξ η z₀ b n₀ k β ε κ δ τ τ₁ w q z ν L₀ A H)

set_option maxHeartbeats 3200000 in
include h in
theorem Prepared.late (l : ℕ) (lp : 1 ≤ l) (c : Cutoffs N n)
    (small : c₀ ≤ 1/(100*μ:ℝ)) (tiny : 2*c.θ ≤ 1/(100*μ:ℝ)) (hp : 0 < τ₀)
    (rate_bound : 3*rate N n ≤ η) (contacts : 3*rate N n ≤ 100*w)
    (hr : 100*w ≤ 1) (ha : c₀ ≤ 1/10000) (tc : c.θ ≤ θ)
    (init : c₀ ≤ ξ) (later : 2*c.θ ≤ ξ)
    (room : 2*θ ≤ 1/(10*(μ:ℝ))*(20*z₀)/100) :
    ∀ᶠ d : ℕ in atTop, ∃ r p i : ℕ, r+p = d+2 ∧ p = 2^(i+l) ∧ 2 ≤ p ∧
      20*z₀*d ≤ (p:ℝ) ∧ (p:ℝ) < 2*(20*z₀)*d ∧ (p:ℝ) ≤ d/100 ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
        [DecidableEq V] [DecidableEq E] [DecidableRel G.underlying.Adj]
        {α : ℕ → ℝ} {m : ℕ} (X : G.Extraction d n N m α w c₀ β k) (L : X.later.Tests),
        X.later.FixedPartBounds c L c₀ (fixedScale μ) →
        G.delta = d → (∀ x, G.deg x = d) → G.OddCuts → G.mu ≤ μ →
        ∃ Z : X.Host L μ j (β/8) (3*b) θ η τ₀,
          Z.built.setup.ExactLabels ∧ Late Z.built.setup ((X.later.absorb L).exterior G d)
            ((X.later.absorb L).targets G d X.A) r p j z₀ b κ δ q w ν := by
  let f := ⌈400/τ₀⌉₊+8
  obtain ⟨m₁,a,σ,good⟩ := h.threshold f (exponent 1 j) l lp
  filter_upwards [good,virtual_cost f h.costs.zp] with d hd cost
  obtain ⟨scale,ready,big,large,r,p,i,pal,power,two,low,high,tinyP,target,s⟩ := hd
  refine ⟨r,p,i,pal,power,two,low,high,tinyP,?_⟩
  intro V E _ _ G _ _ _ α m X L parts degree reg odd mult
  obtain ⟨Z,labels,first⟩ := X.proposition_14_7 L c parts h.host h.many scale degree
    reg odd mult ready big small tiny hp target rate_bound contacts hr ha tc init later
    h.tp h.tl h.ep h.el large h.room s
  refine ⟨Z,labels,from_early Z.built.setup _ _ first Z.built.virtual Z.mult Z.pads
    reg (X.pad_bounds L c parts hr ha) (X.group_point L c parts tc) h.costs.mp
    X.positive two pal high.le cost ?_⟩
  linarith only [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_left low (show 0 ≤ 1/(10*(μ:ℝ)) by positivity)]

end
end MultiTotal.Residual
