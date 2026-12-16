import MultiResidual.Remaining
import MultiMain.Capacity
import MultiAttach.Input
import MultiFinal.StructureScale

/-! Hypotheses on the surviving edges, before moving any endpoints. -/

namespace MultiTotal.Replacement

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq E]

structure Before (G : Graph V E) (W : Finset V) (R : Finset E) (S : I → Finset V)
    (p d μ k n : ℕ) (g θ θ₁ γ : ℝ) : Prop where
  scale : FinalStep.Scale μ p d θ θ₁ γ k
  positive : 1 ≤ p
  apart : Pairwise fun i j => Disjoint (S i) (S j)
  degree : ∀ x, G.deg x + 1 ≤ p
  thin : ∀ x y, (G.bundle x y).card ≤ μ
  tiny : ∀ x ∉ W, (G.deg x : ℝ) ≤ 1/(10*(μ:ℝ))*p/100
  exposed : ∀ i, 1/(10*(μ:ℝ))*p/8 ≤ (G.boundary (S i)).card
  room : ∀ x ∈ W, x ∈ Odd.untouched S → ∀ i,
    (G.deg x : ℝ) ≤ (p:ℝ)-p/10 ∨
    0.8*(k:ℝ) ≤ ((Odd.away G (S i) x).card:ℝ) ∨
    θ₁*p/20 ≤ ((Odd.away G (S i) x).card:ℝ)
  compensation : ∀ x ∈ W, (k:ℝ)-1-6*(d:ℝ)^((7:ℝ)/8) ≤
    (p:ℝ) - G.deg x + (G.star R x).card
  gap : ∀ Y ⊆ W, Y.card ≤ n →
    2*((G.inside Y ∩ R).card:ℝ) ≤ (1-g)*k*Y.card
  size : p ≤ n
  power : (μ:ℝ) ≤ g*k - 1 - 6*(d:ℝ)^((7:ℝ)/8)

end
end MultiTotal.Replacement
