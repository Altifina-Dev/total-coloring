import TotalColoring.ContactEstimateMeanFactors
import TotalColoring.ContactMixedCov

/-!
# Mean predictable contact cost

Only real second vertices contribute to the covariance correction.
For each first vertex use the entry bound on these vertices and sum
the mixed covariance row. The original row mass includes the leaves.
-/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    [Fintype C] [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}
    {τ₁ : ℝ}

theorem estimate_mean_row (hB : W.process.recipe.calibrated B) (j : Fin R) (c : C)
    (x : Z) (hx : x ∈ W.real) (f : Z → ℝ) (nn : ∀ y, 0 ≤ f y)
    (row : ∑ y, f y ≤ 1) (cap : ∀ y ∈ W.real, f y ≤ τ₁ / W.degree) :
    (∑ y, f y * B.source.law.avg
      (fun z => W.firstFactor B j x z * W.secondFactor B j c y z)) ≤
      1 + 768 * W.covarianceConstant * τ₁ / (W.epsilon ^ 2 * W.gamma) := by
  let cov (y : Z) := |B.source.law.prob (fun z =>
      W.schedule.vacant j.val (W.graph.incident x) z ∧
      W.schedule.vacant j.val (W.graph.observed y c) z) -
    W.vertex B j.val x * W.combined B j.val y c|
  let coeff := τ₁ / W.degree * (256 / (W.epsilon ^ 2 * W.gamma))
  have ep := W.epsilon_pos
  have gp := W.gamma_pos
  have dp := W.positive
  have nonneg : 0 ≤ coeff := mul_nonneg ((nn x).trans (cap x hx)) (by positivity)
  have bound : ∑ y ∈ W.real, cov y ≤ 3 * W.covarianceConstant * W.degree :=
    W.mixed_covariance hB j x c
  calc
    _ ≤ ∑ y, (f y + if y ∈ W.real then coeff * cov y else 0) := by
      apply sum_le_sum
      intro y _
      by_cases hy : y ∈ W.real
      · rw [ite_eq_left hy]
        exact W.estimate_factor j c hB x y hy (nn y) (cap y hy)
      · rw [ite_eq_right hy, W.estimate_leaf j c hB x y hy, mul_one, add_zero]
    _ ≤ 1 + coeff * (3 * W.covarianceConstant * W.degree) := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
      exact add_le_add row (mul_le_mul_of_nonneg_left bound nonneg)
    _ = _ := by
      unfold coeff
      field_simp
      ring

private theorem average_div {Ω : Type} (μ : Law Ω) (f : Ω → ℝ) (a : ℝ) :
    μ.avg (fun z => f z / a) = μ.avg f / a := by
  simp only [Law.avg, ← mul_div_assoc, sum_div_const]

theorem estimate_mean (hB : W.process.recipe.calibrated B) (j : Fin R) (c : C)
    (F : Z → Z → ℝ) (u : Z → ℝ) (hu : ∀ x, 0 ≤ u x) (hF : ∀ x y, 0 ≤ F x y)
    (rows : ∀ x ∈ W.real, ∑ y, F x y ≤ 1)
    (cap : ∀ x ∈ W.real, ∀ y ∈ W.real, F x y ≤ τ₁ / W.degree) :
    B.source.law.avg (W.estimate B j c F u) ≤
      (1 + 768 * W.covarianceConstant * τ₁ / (W.epsilon ^ 2 * W.gamma)) *
        (∑ x ∈ W.real, u x) / W.degree := by
  let μ := B.source.law
  let H (x y : Z) (z : Run P R) := W.firstFactor B j x z * W.secondFactor B j c y z
  let row (x : Z) (z : Run P R) := ∑ y, u x * F x y * H x y z
  change μ.avg (fun z => (∑ x ∈ W.real, row x z) / W.degree) ≤ _
  rw [average_div, μ.avg_sum W.real row]
  apply div_le_div_of_nonneg_right _ W.positive.le
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  calc
    μ.avg (row x) = u x * ∑ y, F x y * μ.avg (H x y) := by
      rw [show μ.avg (row x) = ∑ y, μ.avg (fun z => u x * F x y * H x y z) from
        μ.avg_sum univ (fun y z => u x * F x y * H x y z), mul_sum]
      apply sum_congr rfl
      intro y _
      rw [μ.avg_mul _ (H x y), mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (W.estimate_mean_row hB j c x hx (F x) (hF x) (rows x hx) (cap x hx))
      (hu x)).trans_eq (mul_comm _ _)

end
end TotalColoring.Selection.VacancyData
