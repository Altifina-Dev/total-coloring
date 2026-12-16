import MultiReplacement.Choose
import MultiReplacement.Input
import MultiReplacement.Numeric

/-! Construct the groups and their coloring on the remaining graph. -/

namespace MultiTotal.Replacement

open Finset Attach
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype I] {G : Graph V E}
    {D R : Finset E} {W Z : Finset V} {S : I → Finset V}
    {p d μ k n : ℕ} {g θ θ₁ γ η : ℝ}

theorem assemble_late (h : Residual.Remaining G D R W Z p d μ k n g)
    (sc : FinalStep.Scale μ p d θ θ₁ γ k) (localScale : Attach.Scale p d θ γ η)
    (apart : Pairwise fun i j => Disjoint (S i) (S j))
    (many : ∀ i, 1/(10*(μ:ℝ))*p/8 ≤ (G.boundary (S i) ∩ D).card)
    (free : ∀ x ∈ W, x ∈ Odd.untouched S → x ∈ Z → ∀ i,
      0.8*(k:ℝ) ≤ ((Odd.away G (S i) x ∩ D).card:ℝ) ∨
      θ₁*p/20 ≤ ((Odd.away G (S i) x ∩ D).card:ℝ))
    (size : p ≤ n) (power : (μ:ℝ) ≤ g*k - 1 - 6*(d:ℝ)^((7:ℝ)/8))
    (parts : ∀ i, Branch G D (S i) p d η) :
    Colored (G.spanning D) S p θ ∧ ∃ c : E → Fin p, ∀ x, Set.InjOn c (G.star D x) := by
  have data := before h sc localScale.positive apart many free size power
  have done := data.attach fun i => (parts i).ready localScale
  obtain ⟨c,ok⟩ := done.original
  exact ⟨done,_,extend_proper G D c ⟨0,localScale.positive⟩ ok⟩

end
end MultiTotal.Replacement
