import TotalColoring.ContactRun

/-! Composition from the vacancy induction to simultaneous selection
with light-contact deletions. The loss of the earlier deletions and
the forced-trial estimates are separate inputs. -/

namespace TotalColoring.Selection.ContactData

open Finset
open scoped Classical
noncomputable section

variable {P V S Z C I J : Type} [Fintype P] [DecidableEq P] [DecidableEq Z]
    [Fintype C] [DecidableEq C] [Fintype S] [Fintype I] [Fintype J] {R : ℕ}
    (D : ContactData P V C S) (M : MenuData P Z C) (T : M.Parameters R)
    (K : P → Run P R → Prop) (mask : P → Finset P)
    (A : I → Finset Z) (U : J → Finset P) (k : J → ℕ)

theorem calibrated (steps : (M.toVacancyData T).SmallSteps)
    (simple : ∀ p, M.full p ≠ 0 → M.a p ≠ M.b p) (htau : 0 ≤ M.tau)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / M.degree = 1 - T.epsilon / 8)
    (rule : (M.toVacancyData T).FinalRule K mask)
    (self : ∀ p, p ∈ mask p) (sym : ∀ p q, q ∈ mask p → p ∈ mask q)
    {d r q : ℕ} (counts : (M.toVacancyData T).Counts (D.jointMask mask) A (Sum.elim U D.tests) d r q)
    (sets : ∀ i, A i ⊆ M.real ∧ ((A i).card : ℝ) ≤ M.degree)
    {err small core : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * M.tau + ((M.toVacancyData T).badFactor + 1) * M.tau₁ + core ≤ T.epsilon / 6)
    (fine : err + small ≤ T.epsilon / 50)
    (miss : ∀ i, ∀ v ∈ A i, (∑ j, T.sigma j) * (M.missedAt v).card / M.degree ≤ err)
    (base : let W := M.toVacancyData T
            ∀ B, W.process.recipe.calibrated B → ∀ i, ∀ v ∈ A i,
              ∑ p ∈ W.graph.incident v, B.source.law.prob
                (fun x => W.schedule.selected R x p ∧ ¬K p x) ≤ M.tau + 3 * core / 10 + small)
    (tails : let W := M.toVacancyData T
             ∀ B, W.process.recipe.calibrated B → ∀ p,
               D.ForcedTail W (fun q y => W.schedule.selected R y q) B p)
    {b m : ℝ} (budget : D.Budget (M.toVacancyData T) mask b m (localRisk (dependencyLimit d r q R)))
    (load : (M.toVacancyData T).OpenBudget U k (localRisk (dependencyLimit d r q R))) :
    let W := M.toVacancyData T
    ∃ B, W.process.recipe.calibrated B ∧ ∃ x, W.GoodRun B (D.joint W K) A U k x ∧
      ∀ c s, D.load (D.joint W K) c s D.θ x ≤ D.ν := by
  let W := M.toVacancyData T
  obtain ⟨B, cal⟩ := W.process.exists_calibrated
  refine ⟨B, cal, D.run W K mask A U k cal rule self sym counts sets ?_ budget load⟩
  intro i v hv
  have loss := D.vertex_loss W K cal v (base B cal i v hv) budget.rows (tails B cal)
  exact M.kept_vertex T cal steps simple htau endtime _ (D.joint_retained W K) v
    ((sets i).1 hv) nonneg (miss i v hv) scale fine loss

end
end TotalColoring.Selection.ContactData
