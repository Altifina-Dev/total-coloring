import TotalColoring.ContactSensitivityPoint

/-! Sensitivity and root mass of the predictable cost. The factors
at an ordered pair of vertices can change only through the two
vacancy tests of that pair. Sum over the changed paths last to get
the weight of each path in the sensitivity bound. -/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}
    [Fintype Z] (F : Z → Z → ℝ) (u : Z → ℝ) (c : C)

def estimateWeights (q : P) :=
  256 / (W.epsilon ^ 2 * W.gamma) / W.degree *
    ∑ x ∈ W.real, ∑ y, u x * F x y * W.estimateHit c x y q

theorem estimateWeights_nonneg (hu : ∀ x, 0 ≤ u x) (hF : ∀ x y, 0 ≤ F x y) (q : P) :
    0 ≤ W.estimateWeights F u c q := by
  have ep := W.epsilon_pos
  have gp := W.gamma_pos
  have dp := W.positive
  exact mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hu x) (hF x y)) (W.estimateHit_nn c x y q))

theorem estimate_sensitive (j : Fin R) (hB : W.process.recipe.calibrated B)
    (hu : ∀ x, 0 ≤ u x) (hF : ∀ x y, 0 ≤ F x y) :
    W.schedule.Sensitive j.val (W.estimate B j c F u) (W.estimateWeights F u c) := by
  intro z z'
  rw [← sum_filter]
  unfold estimate estimateWeights
  rw [← sub_div, abs_div, abs_of_pos W.positive, ← mul_sum, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right W.positive, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro y _
  have nn := mul_nonneg (hu x) (hF x y)
  rw [← mul_sub, abs_mul, abs_of_nonneg nn, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left (W.factor_change j c hB x y z z') nn).trans_eq
    (mul_left_comm _ _ _)

omit [Fintype Z] in
theorem estimateHit_mass (x y : Z) :
    ∑ q, W.estimateHit c x y q * W.weight q ≤ 4 * W.degree := by
  have nn (q : P) := (W.weights q).1
  have inc := W.graph.incident_mass W.weight nn W.rows x
  rw [mul_one] at inc
  have dp := W.positive
  have obs := W.graph.observed_mass W.weight nn
    (by positivity : 0 ≤ W.degree / 2) (by linarith only [W.degree_ge] : 2 ≤ W.degree)
    W.colours W.size (fun v a => (W.rows v a).trans_eq (by field_simp)) y c
  unfold estimateHit
  by_cases hy : y ∈ W.real
  all_goals
    simp only [hy, true_and, false_and, ite_false, add_mul, ite_mul, one_mul, zero_mul,
      sum_add_distrib, sum_const_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
    linarith only [inc, obs, W.colours, dp]

/-- Row mass M for F gives a raw root weight proportional to M.
The conversion to two-copy opening probabilities supplies the
additional inverse degree factor in the cost bound. -/
theorem estimate_weight_sum (hu : ∀ x, 0 ≤ u x) (hF : ∀ x y, 0 ≤ F x y)
    {M : ℝ} (rows : ∀ x ∈ W.real, ∑ y, F x y ≤ M) :
    ∑ q, W.estimateWeights F u c q * W.weight q ≤
      4 * (256 / (W.epsilon ^ 2 * W.gamma)) * M * ∑ x ∈ W.real, u x := by
  let A (q : P) (x y : Z) := u x * F x y * W.estimateHit c x y q
  let K := 256 / (W.epsilon ^ 2 * W.gamma)
  have ep := W.epsilon_pos
  have gp := W.gamma_pos
  have dp := W.positive
  have swap : ∑ q, (∑ x ∈ W.real, ∑ y, A q x y) * W.weight q =
      ∑ x ∈ W.real, ∑ y, u x * F x y * ∑ q, W.estimateHit c x y q * W.weight q := by
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
    exact sum_congr rfl fun q _ => mul_assoc _ _ _
  calc
    _ = K / W.degree * ∑ q, (∑ x ∈ W.real, ∑ y, A q x y) * W.weight q := by
      rw [mul_sum]
      exact sum_congr rfl fun q _ => mul_assoc _ _ _
    _ ≤ K / W.degree * ∑ x ∈ W.real, u x * M * (4 * W.degree) := by
      rw [swap]
      apply mul_le_mul_of_nonneg_left _ (by unfold K; positivity)
      apply sum_le_sum
      intro x hx
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rows x hx) (hu x)) (by positivity))
      rw [mul_sum, sum_mul]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (W.estimateHit_mass c x y) (mul_nonneg (hu x) (hF x y))
    _ = _ := by
      rw [← sum_mul, ← sum_mul]
      change _ = 4 * K * M * ∑ x ∈ W.real, u x
      field_simp

theorem estimate_root_budget (hu : ∀ x, 0 ≤ u x) (hF : ∀ x y, 0 ≤ F x y)
    (rows : ∀ x ∈ W.real, ∑ y, F x y ≤ 1) :
    2 * W.budgetConstant / W.degree * (∑ q, W.estimateWeights F u c q * W.weight q) ≤
      8 * W.budgetConstant * (256 / (W.epsilon ^ 2 * W.gamma)) *
        (∑ x ∈ W.real, u x) / W.degree := by
  have dp := W.positive
  have nn := W.budget_nn
  exact (mul_le_mul_of_nonneg_left (W.estimate_weight_sum F u c hu hF rows)
    (by positivity)).trans_eq (by ring)

end
end TotalColoring.Selection.VacancyData
