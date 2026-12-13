import TotalColoring.ContactForce
import TotalColoring.CountBudget

/-! Section 8. Forcing a single trial changes the opening law only at
its path. In the two-copy walk count this adds at most two to the mass
of a row and at most twice the weight of the path to the root mass. -/

namespace TotalColoring.Selection

open Finset
open scoped Classical

variable {P Z C : Type} [DecidableEq P] {R : ℕ}

namespace BitTable

variable (B : BitTable P R) (S : Schedule P (PathRecord R)) (p : P) (i : Fin R)

theorem force_open_else {q : P} (hne : q ≠ p) :
    (B.force p i).source.openRate S q = B.source.openRate S q := by
  simp only [Source.openRate, B.force_else p i hne]

theorem force_pair_else {q : P} (hne : q ≠ p) :
    (B.force p i).source.pairRate S q = B.source.pairRate S q := by
  simp only [Source.pairRate, B.force_else p i hne]

omit [DecidableEq P] in
private theorem open_unit (q : P) : B.source.openRate S q ≤ 1 := by
  unfold Source.openRate
  refine le_trans ?_ (B.source.total q).le
  exact sum_le_sum fun a _ => by
    split
    · exact le_rfl
    · exact B.source.nonneg q a

theorem force_open_rate (q : P) :
    (B.force p i).source.openRate S q ≤ B.source.openRate S q + if q = p then 1 else 0 := by
  by_cases h : q = p
  · rw [ite_eq_left h]
    have nn := B.source.pair_bounds S q
    have old : 0 ≤ B.source.openRate S q := by linarith only [nn.1, nn.2]
    exact ((B.force p i).open_unit S q).trans (le_add_of_nonneg_left old)
  · rw [B.force_open_else S p i h, ite_eq_right h, add_zero]

theorem force_pair_rate (q : P) :
    (B.force p i).source.pairRate S q ≤ B.source.pairRate S q + if q = p then 2 else 0 := by
  by_cases h : q = p
  · rw [ite_eq_left h]
    have old := (B.source.pair_bounds S q).1
    have unit := (B.force p i).open_unit S q
    linarith only [old, unit, ((B.force p i).source.pair_bounds S q).2]
  · rw [B.force_pair_else S p i h, ite_eq_right h, add_zero]

/-- No calibration is needed to compare the two laws on any set of
paths. Only the weight at the forced coordinate contributes to the error. -/
theorem force_pair_sum (U : Finset P) (w : P → ℝ) (nn : ∀ q, 0 ≤ w q) :
    ∑ q ∈ U, w q * (B.force p i).source.pairRate S q ≤
      (∑ q ∈ U, w q * B.source.pairRate S q) + 2 * w p := by
  have le := sum_le_sum (s := U) (fun q _ => mul_le_mul_of_nonneg_left
    (B.force_pair_rate S p i q) (nn q))
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq'] at le
  apply le.trans
  apply add_le_add_right
  split
  · exact (mul_comm _ _).le
  · exact mul_nonneg (by norm_num) (nn _)

end BitTable

namespace VacancyData

variable [Fintype P] [DecidableEq Z] [DecidableEq C] [Fintype C]
    (W : VacancyData P Z C R) {B : BitTable P R}

theorem force_open_bound (hB : W.process.recipe.calibrated B) (p : P) (i : Fin R) (q : P) :
    (B.force p i).source.openRate W.schedule q ≤
      W.budgetConstant * W.weight q / W.degree + if q = p then 1 else 0 := by
  have bound := W.trial_bounds hB (n := R) le_rfl q
  exact (B.force_open_rate W.schedule p i q).trans
    (add_le_add_left (bound.1.trans bound.2) _)

theorem force_pair_charge (hB : W.process.recipe.calibrated B) (p : P) (i : Fin R) (U : Finset P) :
    ∑ q ∈ U, (B.force p i).source.pairRate W.schedule q ≤
      2 * W.budgetConstant / W.degree * (∑ q ∈ U, W.weight q) + 2 := by
  have le := B.force_pair_sum W.schedule p i U (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul, mul_one] at le
  exact le.trans (add_le_add_left (W.pair_charge hB U) _)

theorem force_closed_budget (hB : W.process.recipe.calibrated B) (p : P) (i : Fin R) (q : P) :
    ∑ r ∈ insert q (W.schedule.adj q), (B.force p i).source.pairRate W.schedule r ≤
      12 * W.budgetConstant + 2 := by
  have le := B.force_pair_sum W.schedule p i (insert q (W.schedule.adj q))
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul, mul_one] at le
  exact le.trans (add_le_add_left (W.closed_budget hB q) _)

theorem force_root_budget (_hB : W.process.recipe.calibrated B) (p : P) (i : Fin R)
    (w : P → ℝ) (nn : ∀ q, 0 ≤ w q) (cap : ∀ q, w q ≤ 1) :
    ∑ q, w q * (B.force p i).source.pairRate W.schedule q ≤
      (∑ q, w q * B.source.pairRate W.schedule q) + 2 := by
  refine (B.force_pair_sum W.schedule p i univ w nn).trans ?_
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (cap p)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_one _)) _

end VacancyData
end TotalColoring.Selection
