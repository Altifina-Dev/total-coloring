import TotalColoring.FlowPolynomialSize
import TotalColoring.ContactBudget
import TotalColoring.OpenThreshold

/-! Section 8. Choose a polynomial and a single degree threshold
for both concentration estimates before introducing the degree,
the number of colors or any host data. -/

namespace TotalColoring.Flow

open Oriented.System Selection

theorem holder_polynomial (L ν ε γ μ η : ℝ) (n R : ℕ) :
    ∃ c e D : ℕ, ∀ d ≥ D, ∀ r ≤ d, HolderBounds L n r d c e ∧
      ContactData.budgetThreshold R (Zones.growthExponent n R e) ν ε
        (lambdaBeta ε γ) ((Zones.growthCoefficient n R c : ℝ) + 1) 6 ≤ d ∧
      openThreshold n R c e μ η ≤ d := by
  obtain ⟨c, e, size⟩ := holder_sizes L n
  let d₁ := ContactData.budgetThreshold R (Zones.growthExponent n R e) ν ε
    (lambdaBeta ε γ) ((Zones.growthCoefficient n R c : ℝ) + 1) 6
  let d₂ := openThreshold n R c e μ η
  refine ⟨c, e, max 1 (max d₁ d₂), ?_⟩
  intro d hd r rd
  obtain ⟨one, big⟩ := max_le_iff.mp hd
  exact ⟨size d one r rd, max_le_iff.mp big⟩

end TotalColoring.Flow
