import TotalColoring.SelectionLocalScore

/-!
# Total opening charge for the waiting score

Sum the opening bounds at each tested vertex and use the colour
budget. A path with both ends in the test can be counted twice in
this upper bound. Doubling the opening rates allows both copies.
-/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P V C : Type} [Fintype P] [DecidableEq P] [DecidableEq V]
  [DecidableEq C] [Fintype C] {R : ℕ} (W : VacancyData P V C R) {B : BitTable P R}

theorem incident_open (hB : W.process.recipe.calibrated B) (v : V) :
    ∑ q ∈ W.graph.incident v, B.source.openRate W.schedule q ≤ W.budgetConstant := by
  have hc : 0 ≤ W.budgetConstant := by unfold budgetConstant lambdaBeta; positivity
  have wt := W.graph.incident_mass W.weight (fun q => (W.weights q).1) W.rows v
  rw [mul_one] at wt
  calc
    _ ≤ ∑ q ∈ W.graph.incident v, W.budgetConstant * W.weight q / W.degree := by
      apply sum_le_sum
      intro q _
      have h := W.trial_bounds hB (n := R) le_rfl q
      exact h.1.trans h.2
    _ = W.budgetConstant * (∑ q ∈ W.graph.incident v, W.weight q) / W.degree := by
      rw [← sum_div_const, ← mul_sum]
    _ ≤ _ := (div_le_iff₀ W.positive).mpr (mul_le_mul_of_nonneg_left (wt.trans W.colours) hc)

theorem scoreWeight_budget (hB : W.process.recipe.calibrated B) (A : Finset V)
    (size : (A.card : ℝ) ≤ W.degree) :
    ∑ q, W.scoreWeight A q * 2 * B.source.openRate W.schedule q ≤ 4 * W.budgetConstant := by
  let X := A.biUnion W.graph.incident
  have hc : 0 ≤ W.budgetConstant := by unfold budgetConstant lambdaBeta; positivity
  have hd := W.positive
  have nn (q : P) : 0 ≤ B.source.openRate W.schedule q := by
    have h := B.source.pair_bounds W.schedule q
    linarith only [h.1, h.2]
  have cover : ∑ q ∈ X, B.source.openRate W.schedule q ≤ W.degree * W.budgetConstant :=
    (row_cover X A W.graph.incident _ nn (fun _ h => mem_biUnion.mp h)
      (fun v _ => W.incident_open hB v)).trans (mul_le_mul_of_nonneg_right size hc)
  calc
    _ = 2 / W.degree * 2 * ∑ q ∈ X, B.source.openRate W.schedule q := by
      rw [mul_sum, ← univ_inter X, ← sum_ite_mem]
      apply sum_congr rfl
      intro q _
      by_cases h : ∃ v ∈ A, q ∈ W.graph.incident v <;> simp [scoreWeight, X, h]
    _ ≤ 2 / W.degree * 2 * (W.degree * W.budgetConstant) :=
      mul_le_mul_of_nonneg_left cover (by positivity)
    _ = _ := by field_simp; ring

theorem scoreWeight_doubled (hB : W.process.recipe.calibrated B) (A : Finset V)
    (size : (A.card : ℝ) ≤ W.degree) :
    ∑ q, W.scoreWeight A q * (2 * B.source.openRate W.schedule q) ≤ 4 * W.budgetConstant := by
  simpa only [mul_assoc] using W.scoreWeight_budget hB A size

end
end TotalColoring.Selection.VacancyData
