import TotalColoring.ContactNumbers
import TotalColoring.ContactCostEstimate
import TotalColoring.ContactEstimateMean
import TotalColoring.ContactSensitivityCap

/-! Build the predictable cost witness using the actual matrix of
retained path weights. The only probabilistic input is calibration
of the product experiment. -/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}
    (j : Fin R) (c : C)

variable [Fintype Z] {τ₁ A L δ E r : ℝ}

theorem matrix_cost (hB : W.process.recipe.calibrated B)
    (h : W.CostNumbers τ₁ A L δ E)
    (entry : ∀ x ∈ W.real, ∀ y ∈ W.real, W.matrix c x y ≤ τ₁ / W.degree)
    (u : Z → ℝ) (hu : ∀ x, 0 ≤ u x) (cap : ∀ x, u x ≤ r) (hr : 0 ≤ r)
    (mass : ∑ x ∈ W.real, u x ≤ A * W.degree) (scale : 2 * r ≤ W.degree * τ₁) :
    Nonempty (W.CostBound B (W.realCharge c u) j
      (8 * W.sigma j * L / W.stage j) (E * r)) := by
  have hn := W.matrix_nn c
  have rows (x : Z) (_ : x ∈ W.real) := W.matrix_rows c x
  have cols (y : Z) (_ : y ∈ W.real) : ∑ x ∈ W.real, W.matrix c x y ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hn x y)).trans
      (W.matrix_cols c y)
  have dp := W.positive
  have lp := W.stage_pos j
  have sn := (W.inc j).1
  have bn := W.budget_nn
  have ep := W.epsilon_pos
  have gp := W.gamma_pos
  have total := mass.trans (mul_le_of_le_one_left dp.le h.size)
  have up := mul_le_mul_of_nonneg_left (min_le_right r τ₁) W.scale_nn
  have mn : 0 ≤ min r τ₁ := le_min hr h.entry
  have scalar (a : ℝ) (ha : 0 ≤ a) : a * (∑ x ∈ W.real, u x) / W.degree ≤ a * A := by
    rw [div_le_iff₀ dp, mul_assoc]
    exact mul_le_mul_of_nonneg_left mass ha
  refine ⟨{
    f := W.estimate B j c (W.matrix c) u
    w := W.estimateWeights (W.matrix c) u c
    cap := W.contactScale * min r τ₁
    roots := W.contactRoots A
    margin := δ
    threshold := L
    positive := h.gap
    unit := ⟨mul_nonneg W.scale_nn mn, up.trans h.unit⟩
    bound := fun q => ⟨W.estimateWeights_nonneg _ _ _ hu hn q,
      W.estimate_cap _ _ _ hu hn rows cols entry total h.entry hr cap scale q⟩
    sum := (W.estimate_root_budget _ _ _ hu hn rows).trans (scalar _ (by positivity))
    sensitive := W.estimate_sensitive _ _ _ j hB hu hn
    controls := fun z hz => (W.cost_estimate j c hB u hu z).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity)) lp.le)
    mean := ?_
    fourth := W.scaled_fourth j h hr
  }⟩
  have pos : 0 ≤ W.impactBound (2 * j.val) := by unfold impactBound; positivity
  have me := (W.estimate_mean hB j c _ u hu hn rows entry).trans (scalar _ (W.mean_nn h.entry))
  exact (add_le_add_left (add_le_add me (mul_le_mul_of_nonneg_right up pos)) δ).trans (h.mean j)

end
end TotalColoring.Selection.VacancyData
