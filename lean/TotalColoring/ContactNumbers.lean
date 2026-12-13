import TotalColoring.ContactControl

/-! Sufficient numerical conditions for the contact estimate. The
fourth moment at weight r costs at most a constant times τ₁ r.
The constants can be fixed before the particular contact or path. -/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}
    (j : Fin R) (c : C)

def contactScale := 4 * (256 / (W.epsilon ^ 2 * W.gamma))

def contactRoots (A : ℝ) :=
  8 * W.budgetConstant * (256 / (W.epsilon ^ 2 * W.gamma)) * A

def contactMean (τ₁ : ℝ) :=
  1 + 768 * W.covarianceConstant * τ₁ / (W.epsilon ^ 2 * W.gamma)

theorem scale_nn : 0 ≤ W.contactScale := by
  have ep := W.epsilon_pos
  have gp := W.gamma_pos
  unfold contactScale
  positivity

theorem mean_nn {τ₁ : ℝ} (ht : 0 ≤ τ₁) : 0 ≤ W.contactMean τ₁ := by
  have ep := W.epsilon_pos
  have gp := W.gamma_pos
  have nn := W.budget_nn
  unfold contactMean covarianceConstant lambdaSeven
  positivity

structure CostNumbers (τ₁ A L δ E : ℝ) : Prop where
  entry : 0 ≤ τ₁
  size : A ≤ 1
  limit : 0 ≤ L
  gap : 0 < δ
  unit : W.contactScale * τ₁ ≤ 1
  mean : ∀ i : Fin R, W.contactMean τ₁ * A +
    W.contactScale * τ₁ * W.impactBound (2 * i.val) + δ ≤ L
  price : ∀ i : Fin R, W.historyPrice i.val W.contactScale (W.contactRoots A) 2 * τ₁ ≤
    E * δ ^ (2 * 2)
  small : R * E ≤ W.epsilon / (200 * W.budgetConstant)

variable {τ₁ A L δ E r : ℝ}

theorem scaled_fourth (h : W.CostNumbers τ₁ A L δ E) (hr : 0 ≤ r) :
    W.historyPrice j.val (W.contactScale * min r τ₁) (W.contactRoots A) 2 ≤
      E * r * δ ^ (2 * 2) := by
  have pos : 0 ≤ W.historyPrice j.val W.contactScale (W.contactRoots A) 2 := by
    unfold historyPrice
    dsimp only
    exact mul_nonneg (by norm_num [Source.budget]) (sq_nonneg _)
  have bound : min r τ₁ ^ 2 ≤ τ₁ * r := by
    rw [sq]
    exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min hr h.entry) h.entry
  calc
    _ = W.historyPrice j.val W.contactScale (W.contactRoots A) 2 * min r τ₁ ^ 2 := by
      unfold historyPrice
      dsimp only
      rw [mul_right_comm W.contactScale, mul_pow, mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_left bound pos).trans (by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (h.price j) hr).trans_eq (mul_right_comm _ _ _))

theorem risk_sum (h : W.CostNumbers τ₁ A L δ E) (hr : 0 ≤ r) :
    R * (E * r) ≤ W.epsilon * r / (200 * W.budgetConstant) := by
  rw [← mul_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h.small hr

end
end TotalColoring.Selection.VacancyData
