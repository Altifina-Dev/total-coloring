import TotalColoring.ContactPriceScale
import TotalColoring.ContactThreshold

/-! A uniform degree threshold for the two moment conditions in the
contact budget. The two gaps may differ, but both tests use the same
cutoff, scale constant and moment order. -/

namespace TotalColoring.Selection.ContactData

open Finset
noncomputable section

def budgetThreshold (R p : ℕ) (ν ε Λ c B : ℝ) : ℕ :=
  max (VacancyData.contactThreshold R p (ν / 4) Λ c (priceScale Λ B))
    (VacancyData.contactThreshold R p (2 * ε / 3) Λ c (priceScale Λ B))

variable {P V S Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z]
    [Fintype C] [DecidableEq C] [Fintype S] {R : ℕ} (D : ContactData P V C S)
    (W : VacancyData P Z C R) (mask : P → Finset P)

theorem budget_of_threshold {b m B c : ℝ} {dep p : ℕ}
    (cutoff : 0 < D.t) (tiny : 2 * D.t ≤ 1) (positive : 0 < D.ν)
    (baseNN : 0 ≤ b) (massNN : 0 ≤ m)
    (rows : ∀ v, ∑ s, D.weight s v ≤ 1)
    (mass : ∀ a s, ∑ q, D.charge a s D.θ q * W.weight q ≤ m)
    (mean : (∑ i, W.sigma i) / W.degree * m ≤ D.ν / 4)
    (maskMass : ∀ q, ∑ r ∈ mask q, W.weight r ≤ b)
    (massUpper : m ≤ W.degree) (baseUpper : b ≤ B * W.degree)
    (scale : W.degree * D.t ^ 16 = 1) (degree : (dep : ℝ) + 1 ≤ c * W.degree ^ p)
    (large : (budgetThreshold R p D.ν W.epsilon W.budgetConstant c B : ℝ) ≤ W.degree) :
    D.Budget W mask b m (localRisk dep) := by
  rw [budgetThreshold, Nat.cast_max, max_le_iff] at large
  refine ⟨cutoff, tiny, positive, baseNN, massNN, rows, mass, mean, maskMass, ?_, ?_⟩
  · obtain ⟨ha, hb, upper, small, bound⟩ := D.small_scale W B cutoff massNN massUpper
    exact ⟨_, W.contactPrice_le_risk large.1 degree (by positivity) scale cutoff
      ha hb upper small bound⟩
  · have et := W.epsilon_pos
    obtain ⟨ha, hb, upper, small, bound⟩ := D.score_scale W B cutoff
      (by linarith only [tiny]) scale massNN massUpper baseNN baseUpper
    exact ⟨_, W.contactPrice_le_risk large.2 degree (by positivity) scale cutoff
      ha hb upper small bound⟩

end
end TotalColoring.Selection.ContactData
