import MultiTransfer.Scale

/-! Specialize the uniform estimates to a degree and a number of colors. -/

namespace MultiTotal.Walk

open Finset Stage
open scoped Classical
noncomputable section

def Affordable (d r n : ℕ) (N γ ε τ τ₂ κ ν θ z : ℝ) : Prop :=
  5 ≤ d ∧ ∀ u : ℝ, γ*d/5 ≤ u →
  ∀ {V P : Type} [DecidableEq V] [Fintype P]
    (M : Fin r → Finset V) (S : Finset V) (W : Finset (Finset V)) (f : P → V → ℝ),
    Tests d N θ z M S W f →
    ∃ m k q : ℕ, Prices d r n (10^8) ε u (2*10^8*(d:ℝ)^((1:ℝ)/3)) (allowance d)
      γ τ τ₂ κ ν M S W f m k q (d+2) θ z

variable {γ ε N τ τ₂ κ ν θ z : ℝ} {n : ℕ}

theorem Targets.affordable (t : Targets τ τ₂ κ ν θ z)
    (gp : 0 < γ) (ep : 0 < ε) (np : 1 ≤ N) (hn : 0 < n) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ r ≤ d, d ≤ 2*r →
      Affordable d r n N γ ε τ τ₂ κ ν θ z := by
  obtain ⟨D,go⟩ := t.prices gp ep np hn
  refine ⟨D,?_⟩
  intro d hd r rd half
  obtain ⟨large,m,k,q,ok⟩ := go d hd
  refine ⟨large,?_⟩
  intro u low V P _ _ M S W f test
  exact ⟨m,k,q,ok r rd half u low M S W f test⟩

end
end MultiTotal.Walk
