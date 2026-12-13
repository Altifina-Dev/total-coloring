import TotalColoring.SelectionVacancyInduction

/-! Mixed covariance of vertex vacancy and joint vertex and colour vacancy. -/

namespace TotalColoring.Selection.VacancyData

open Finset

variable {P Z C : Type*} [Fintype P] [DecidableEq P] [DecidableEq Z] [DecidableEq C]
    [Fintype C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}

/-- The opening rates on the full schedule control the covariance row at
each round, including when the first event tests only vertex vacancy. -/
theorem mixed_covariance (hB : W.process.recipe.calibrated B) (j : Fin R) (x : Z) (c : C) :
    ∑ y ∈ W.real, |B.source.law.prob (fun z =>
        W.schedule.vacant j.val (W.graph.incident x) z ∧
        W.schedule.vacant j.val (W.graph.observed y c) z) -
      W.vertex B j.val x * W.combined B j.val y c| ≤
      3 * W.covarianceConstant * W.degree := by
  have hΛ : 1 ≤ W.budgetConstant := by
    have hpos := mul_pos W.epsilon_pos W.gamma_pos
    unfold budgetConstant lambdaBeta
    rw [le_div_iff₀ (by positivity), one_mul]
    linarith only [mul_le_mul W.small W.small hpos.le zero_le_one]
  have hΛ₀ := zero_le_one.trans hΛ
  have hΔ : 2 ≤ W.degree := le_trans (by norm_num) W.degree_ge
  have hΔ₀ := W.positive
  let w (p : P) := 2 * W.budgetConstant * W.weight p / W.degree
  have hw (p : P) : 2 * B.source.openRate W.schedule p ≤ w p := by
    have h := W.trial_bounds hB (n := R) le_rfl p
    unfold w
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.1.trans h.2) (by norm_num)
  have hw₀ := B.source.weight_nonneg W.schedule w hw
  have hu : 0 ≤ 2 * W.budgetConstant / W.degree := by positivity
  have hrow (y : Z) (a : C) :
      ∑ p ∈ W.graph.row y a, w p ≤ 2 * W.budgetConstant / W.degree := by
    unfold w
    simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (W.rows y a)) (by positivity)
  have hs : W.graph.respects W.schedule := W.graph.respects_tests W.real W.closedOn R R
  have load (p : P) : ∑ q ∈ W.schedule.adj p, w q ≤ 10 * W.budgetConstant := by
    refine le_trans (W.graph.conflict_mass W.schedule hs w hw₀ hu hrow hΔ W.colours W.size p)
      (le_of_eq ?_)
    field_simp
    ring
  have hroot : ∑ p ∈ W.graph.incident x, w p ≤ 5 * W.budgetConstant := by
    have sub : W.graph.incident x ⊆ W.graph.observed x c := fun _ h => mem_union_left _ h
    exact (sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => hw₀ q)).trans
      (W.graph.observed_mass w hw₀ hΛ₀ hΔ W.colours W.size hrow x c)
  have hh := B.source.covariance_sum W.schedule w hw (W.graph.incident x) W.real
    (fun y => W.graph.observed y c) (by positivity) (show 0 ≤ 3 * W.degree by positivity) load
    (W.graph.observed_count W.real c hΔ W.size W.refl
      (fun y hy z hz => (W.closedOn y hy z hz).2)) j.val
  refine hh.trans ?_
  calc
    _ ≤ (5 * W.budgetConstant) * (3 * W.degree) *
        (1 + ((4 * j.val + 1 : ℕ) : ℝ) + 10 * W.budgetConstant) ^ (4 * j.val) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hroot (by positivity)) (by positivity)
    _ = (15 * W.budgetConstant *
        (4 * (j.val : ℝ) + 2 + 10 * W.budgetConstant) ^ (4 * j.val)) * W.degree := by
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (covariance_constants j.isLt.le hΛ).2 hΔ₀.le

end TotalColoring.Selection.VacancyData
