import TotalColoring.ContactBias
import TotalColoring.ContactCost
import TotalColoring.ContactSmall

/-! Conditional contact tails from unconditioned means and
deterministic sensitivity bounds for the predictable costs. -/

namespace TotalColoring.Selection

open Finset
open scoped Classical
noncomputable section

variable {P V S Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z]
    [Fintype C] [DecidableEq C] {R : ℕ}

namespace VacancyData

variable (W : VacancyData P Z C R) {B : BitTable P R}

/-- A history statistic controls the predictable cost. The single-path
weights bound how much the statistic changes on two histories. -/
structure CostBound (B : BitTable P R) (a : P → ℝ) (j : Fin R) (limit risk : ℝ) where
  f : Run P R → ℝ
  w : P → ℝ
  cap : ℝ
  roots : ℝ
  margin : ℝ
  threshold : ℝ
  positive : 0 < margin
  unit : 0 ≤ cap ∧ cap ≤ 1
  bound : ∀ q, 0 ≤ w q ∧ w q ≤ cap
  sum : 2 * W.budgetConstant / W.degree * (∑ q, w q * W.weight q) ≤ roots
  sensitive : W.schedule.Sensitive j.val f w
  controls : ∀ x, f x ≤ threshold → W.process.tests.cost B a j x ≤ limit
  mean : B.source.law.avg f + cap * W.impactBound (2 * j.val) + margin ≤ threshold
  fourth : W.historyPrice j.val cap roots 2 ≤ risk * margin ^ (2 * 2)

theorem cost_tail (hB : W.process.recipe.calibrated B) {a : P → ℝ} {j : Fin R}
    {limit risk : ℝ} (data : W.CostBound B a j limit risk) (p : P) (i : Fin R) :
    (B.force p i).source.law.prob (fun x => limit < W.process.tests.cost B a j x) ≤ risk := by
  let μ := (B.force p i).source.law
  have roots : ∑ q, data.w q * B.source.pairRate W.schedule q ≤ data.roots := by
    refine le_trans ?_ data.sum
    rw [mul_sum]
    refine sum_le_sum fun q _ => ?_
    have h := W.pair_charge hB {q}
    rw [sum_singleton, sum_singleton] at h
    exact (mul_le_mul_of_nonneg_left h (data.bound q).1).trans_eq (mul_left_comm _ _ _)
  have bound : μ.avg data.f + data.margin ≤ data.threshold :=
    (add_le_add_left (W.forced_mean p i data.f data.w hB data.sensitive
      data.unit.1 (fun q => (data.bound q).2)) data.margin).trans data.mean
  have tail := μ.upper_moment data.f 2 data.positive
    ((W.history_moment hB p i j.val data.f data.w data.unit data.bound roots
      data.sensitive 2).trans data.fourth)
  exact (μ.prob_mono (fun x hx =>
    bound.trans (le_of_not_ge (fun h => (not_lt_of_ge (data.controls x h)) hx)))).trans tail

end VacancyData

namespace ContactData

variable (D : ContactData P V C S) (W : VacancyData P Z C R)

structure Predictable (B : BitTable P R) where
  M : Fin R → ℝ
  m : ℝ
  h : ℝ
  cutoff : 0 ≤ D.t
  pos : 0 < D.ν
  mn : ∀ j, 0 ≤ M j
  hm : 0 < m
  ms : ∑ j, M j ≤ m
  hh : h = Real.log (D.ν / (16 * m))
  half : 1 / 2 ≤ h
  tiny : 2 * D.θ ≤ D.ν / 4
  scale : D.θ ≤ h * D.ν / 16
  exp : Real.exp (-(h * D.ν) / (16 * D.θ)) / D.θ ≤ W.epsilon / (200 * W.budgetConstant)
  cost : ∀ p, ∀ v ∈ D.ends p, ∀ s, D.medium s v →
    ∃ err : ℝ, R * err ≤ W.epsilon * D.weight s v / (200 * W.budgetConstant) ∧
      ∀ j, Nonempty (W.CostBound B (D.charge (D.col p) s (D.weight s v)) j (M j) err)

theorem forced_of_predictable {B : BitTable P R} (hB : W.process.recipe.calibrated B)
    (data : D.Predictable W B) (p : P) :
    D.ForcedTail W (fun q y => W.schedule.selected R y q) B p := by
  refine D.forced_of_cost W B p data.M data.cutoff data.pos data.mn data.hm data.ms
    data.hh data.half data.tiny data.scale data.exp ?_
  intro i v hv s hs
  obtain ⟨err, total, each⟩ := data.cost p v hv s hs
  exact ⟨err, total, fun j => W.cost_tail hB (Classical.choice (each j)) p i⟩

end ContactData
end
end TotalColoring.Selection
