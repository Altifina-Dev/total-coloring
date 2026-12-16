import MultiResidual.Threshold
import MultiResidual.Cutoff

/-! The extraction gap may be chosen after all the other
continuous parameters. This gives a degree threshold that is
independent of the order of the input graph. -/

namespace MultiTotal.Residual

open Filter Graph Graph.Selection
open scoped Classical
noncomputable section

set_option maxHeartbeats 1500000 in
def Uniform (μ N j : ℕ) (c₀ lam ρ w q ν κ δ z₀ θ b η k : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ c : Cutoffs N n, c.ρ = ρ ∧ c.lam = lam ∧ c.θ = θ ∧
    3*rate N n ≤ η ∧ 3*rate N n ≤ 100*w ∧
    ∀ α : ℕ → ℝ, (∀ a, 3 ≤ a → 0 < α a) →
      ∃ m : ℕ, 3 ≤ m ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧
        ∀ τ₀ : ℝ, 0 < τ₀ → ∀ l : ℕ, 1 ≤ l →
        ∀ᶠ d : ℕ in atTop, ∃ r p i : ℕ, r+p = d+2 ∧ p = 2^(i+l) ∧ 2 ≤ p ∧
          20*z₀*d ≤ (p:ℝ) ∧ (p:ℝ) < 2*(20*z₀)*d ∧ (p:ℝ) ≤ d/100 ∧
          ∀ {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
            [DecidableEq V] [DecidableEq E] [DecidableRel G.underlying.Adj],
            G.delta = d → (∀ x, G.deg x = d) → G.OddCuts → G.mu ≤ μ →
            ∃ X : G.Extraction d n N m α w c₀ β k, X.FixedConclusions c (fixedScale μ) q ∧
              ∃ L : X.later.Tests, L = X.later.tests c ∧
              ∃ Z : X.Host L μ j (β/8) (3*b) θ η τ₀,
                Z.built.setup.ExactLabels ∧ Late Z.built.setup ((X.later.absorb L).exterior G d)
                  ((X.later.absorb L).targets G d X.A) r p j z₀ b κ δ q w ν

variable {μ N j : ℕ} {c₀ lam ρ w q ν κ δ z₀ θ b η k n₀ ε τ τ₁ z L₀ A H : ℝ}

set_option maxHeartbeats 2200000 in
theorem uniform (h : CutoffBounds μ q c₀ lam ρ w)
    (mp : 4 ≤ μ) (ts : θ ≤ ρ) (kp : 0 < k)
    (room : 2*θ ≤ 1/(10*(μ:ℝ))*(20*z₀)/100)
    (all : ∀ β : ℝ, 0 < β → β ≤ 1 →
      Prepared N μ j θ 0.0005 η z₀ b n₀ k β ε κ δ τ τ₁ w q z ν L₀ A H) :
    Uniform μ N j c₀ lam ρ w q ν κ δ z₀ θ b η k := by
  have one := all 1 zero_lt_one le_rfl
  unfold Uniform
  filter_upwards [h.prepare mp one.many one.tp ts one.ep kp] with n hn
  obtain ⟨c,rho,la,th,rate₁,rate₂,extract⟩ := hn
  refine ⟨c,rho,la,th,rate₁,rate₂,?_⟩
  intro α ap
  obtain ⟨m,ml,β,bp,bl,D₀,hD⟩ := extract α ap
  refine ⟨m,ml,β,bp,bl,?_⟩
  intro τ₀ hp l lp
  have param := all β bp (by linarith only [bl])
  obtain ⟨tiny,later⟩ := h.later (th.le.trans ts)
  filter_upwards [param.late l lp c h.degree tiny hp rate₁ rate₂ h.unit h.small th.le
    h.init later room,eventually_ge_atTop D₀] with d hd big
  obtain ⟨r,p,i,pal,power,two,low,high,tinyP,make⟩ := hd
  refine ⟨r,p,i,pal,power,two,low,high,tinyP,?_⟩
  intro V E _ _ G _ _ _ degree reg odd mult
  obtain ⟨X,res⟩ := hD G d big degree.le mult
  exact ⟨X,res,X.later.tests c,rfl,make X (X.later.tests c) res.2.1 degree reg odd mult⟩

end
end MultiTotal.Residual
