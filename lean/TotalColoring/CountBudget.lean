import TotalColoring.SelectionLocalScoreBudget

/-! Row budgets for the influence walk in the two-copy process. -/

namespace TotalColoring.Selection.VacancyData

open Finset
noncomputable section

variable {P V C : Type} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
    [Fintype C] {R : ℕ} (W : VacancyData P V C R) {B : BitTable P R}
    (hB : W.process.recipe.calibrated B)

theorem budget_nn : 0 ≤ W.budgetConstant := by
  unfold budgetConstant lambdaBeta
  positivity

theorem closed_mass (p : P) :
    ∑ q ∈ insert p (W.schedule.adj p), W.weight q ≤ 6 * W.degree := by
  have large : 2 ≤ W.degree := by linarith only [W.degree_ge]
  have h := W.graph.conflict_mass W.schedule (W.graph.respects_tests W.real W.closedOn R R)
    W.weight (fun q => (W.weights q).1) zero_le_one W.rows large W.colours W.size p
  by_cases hp : p ∈ W.schedule.adj p
  · rw [insert_eq_of_mem hp]
    linarith only [large, h]
  · rw [sum_insert hp]
    linarith only [large, h, (W.weights p).2]

include hB

theorem pair_charge (U : Finset P) :
    ∑ q ∈ U, B.source.pairRate W.schedule q ≤
      2 * W.budgetConstant / W.degree * ∑ q ∈ U, W.weight q := by
  rw [mul_sum]
  refine sum_le_sum fun q _ => (B.source.pair_bounds W.schedule q).2.trans ?_
  have h := W.trial_bounds hB (n := R) le_rfl q
  exact (mul_le_mul_of_nonneg_left (h.1.trans h.2) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (by ring)

theorem closed_budget (p : P) :
    ∑ q ∈ insert p (W.schedule.adj p), B.source.pairRate W.schedule q ≤
      12 * W.budgetConstant := by
  have pos := W.positive
  have nn := W.budget_nn
  refine (W.pair_charge hB _).trans ((mul_le_mul_of_nonneg_left (W.closed_mass p)
    (by positivity)).trans_eq ?_)
  field_simp
  ring

end
end TotalColoring.Selection.VacancyData
