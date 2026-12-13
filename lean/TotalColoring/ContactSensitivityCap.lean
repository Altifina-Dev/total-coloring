import TotalColoring.ContactSensitivity

/-! A path has at most two endpoints and is observed at at most
three times the degree many real vertices. For each of the latter
vertices, either the column bound or the entry bound controls the
weighted column sum. -/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R)
    [Fintype Z] (F : Z → Z → ℝ) (u : Z → ℝ) (c : C)

theorem estimate_cap {r τ₁ : ℝ} (hu : ∀ x, 0 ≤ u x) (hF : ∀ x y, 0 ≤ F x y)
    (rows : ∀ x ∈ W.real, ∑ y, F x y ≤ 1)
    (cols : ∀ y ∈ W.real, ∑ x ∈ W.real, F x y ≤ 1)
    (entry : ∀ x ∈ W.real, ∀ y ∈ W.real, F x y ≤ τ₁ / W.degree)
    (mass : ∑ x ∈ W.real, u x ≤ W.degree)
    (ht : 0 ≤ τ₁) (hr : 0 ≤ r) (cap : ∀ x, u x ≤ r) (scale : 2 * r ≤ W.degree * τ₁)
    (q : P) : W.estimateWeights F u c q ≤
      4 * (256 / (W.epsilon ^ 2 * W.gamma)) * min r τ₁ := by
  have dp := W.positive
  have low : 2 ≤ W.degree := le_trans (by norm_num) W.degree_ge
  let X := W.real.filter fun x => q ∈ W.graph.incident x
  have sub : X ⊆ W.graph.ends q := fun _ hx => (mem_filter.mp (mem_filter.mp hx).2).2
  have xcount : (X.card : ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card sub).trans (W.graph.pair q)
  have left : (∑ x ∈ W.real, ∑ y, u x * F x y *
      (if q ∈ W.graph.incident x then (1 : ℝ) else 0)) ≤ W.degree * min r τ₁ := by
    simp only [← sum_mul]
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    calc
      _ ≤ ∑ _x ∈ X, r := by
        apply sum_le_sum
        intro x hx
        rw [← mul_sum]
        exact (mul_le_of_le_one_right (hu x) (rows x (mem_filter.mp hx).1)).trans (cap x)
      _ = (X.card : ℝ) * r := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * r := mul_le_mul_of_nonneg_right xcount hr
      _ ≤ _ := by
        rcases le_total r τ₁ with h | h
        · rw [min_eq_left h]
          exact mul_le_mul_of_nonneg_right low hr
        · rw [min_eq_right h]
          exact scale
  have each (y : Z) (hy : y ∈ W.real) : ∑ x ∈ W.real, u x * F x y ≤ min r τ₁ := by
    apply le_min
    · calc
        _ ≤ ∑ x ∈ W.real, r * F x y :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (cap x) (hF x y)
        _ ≤ r := by
          rw [← mul_sum]
          exact mul_le_of_le_one_right hr (cols y hy)
    · calc
        _ ≤ ∑ x ∈ W.real, u x * (τ₁ / W.degree) :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (entry x hx y hy) (hu x)
        _ ≤ W.degree * (τ₁ / W.degree) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right mass (div_nonneg ht dp.le)
        _ = τ₁ := by field_simp
  let Y := W.real.filter fun y => q ∈ W.graph.observed y c
  have ycount : (Y.card : ℝ) ≤ 3 * W.degree :=
    W.graph.observed_count W.real c low W.size W.refl
      (fun y hy z hz => (W.closedOn y hy z hz).2) q
  have right : (∑ x ∈ W.real, ∑ y, u x * F x y *
      (if y ∈ W.real ∧ q ∈ W.graph.observed y c then (1 : ℝ) else 0)) ≤
      (3 * W.degree) * min r τ₁ := by
    rw [sum_comm]
    simp only [← sum_mul]
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    have eq : univ.filter (fun y => y ∈ W.real ∧ q ∈ W.graph.observed y c) = Y := by
      ext y
      simp [Y]
    rw [eq]
    calc
      _ ≤ ∑ _y ∈ Y, min r τ₁ := sum_le_sum fun y hy => each y (mem_filter.mp hy).1
      _ = (Y.card : ℝ) * min r τ₁ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ycount (le_min hr ht)
  have total : (∑ x ∈ W.real, ∑ y, u x * F x y * W.estimateHit c x y q) ≤
      4 * W.degree * min r τ₁ := by
    simp only [estimateHit, mul_add, sum_add_distrib]
    exact (add_le_add left right).trans_eq (by ring)
  have ep := W.epsilon_pos
  have gp := W.gamma_pos
  unfold estimateWeights
  exact (mul_le_mul_of_nonneg_left total (by positivity)).trans_eq (by field_simp)

end
end TotalColoring.Selection.VacancyData
