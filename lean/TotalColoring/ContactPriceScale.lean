import TotalColoring.ContactRun

/-! A common constant controls both prices in the contact budget.
Multiplying the mask bound by the square of the cutoff absorbs the
loss in the medium contact tests. The square of that bound leaves
a twelfth power of the cutoff in the price for the score. -/

namespace TotalColoring.Selection.ContactData

noncomputable section

def priceScale (Λ B : ℝ) := 8 + 4 * Λ + 2 * (2 * Λ * (B + 2)) ^ 2

theorem priceScale_ge {Λ : ℝ} (hΛ : 0 ≤ Λ) (B : ℝ) :
    8 ≤ priceScale Λ B ∧ 4 * Λ ≤ priceScale Λ B ∧
      2 * (2 * Λ * (B + 2)) ^ 2 ≤ priceScale Λ B := by
  unfold priceScale
  have sq := sq_nonneg (2 * Λ * (B + 2))
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [sq, hΛ]

variable {P V S Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z]
    [Fintype C] [DecidableEq C] {R : ℕ} (D : ContactData P V C S)
    (W : VacancyData P Z C R) (B : ℝ) {b m : ℝ}

theorem small_scale (ht : 0 < D.t) (hm : 0 ≤ m) (hm' : m ≤ W.degree) :
    0 ≤ 2 * D.t ∧ 0 ≤ 2 * W.budgetConstant / W.degree * m ∧
    2 * W.budgetConstant / W.degree * m ≤ priceScale W.budgetConstant B ∧
    2 * D.t ≤ priceScale W.budgetConstant B * D.t ∧
    2 * D.t * 2 ^ 2 ≤ priceScale W.budgetConstant B * D.t := by
  have pos := W.positive
  have nn := W.budget_nn
  obtain ⟨eight, four, _⟩ := priceScale_ge nn B
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · calc
      _ ≤ 2 * W.budgetConstant / W.degree * W.degree :=
        mul_le_mul_of_nonneg_left hm' (by positivity)
      _ = 2 * W.budgetConstant := by field_simp
      _ ≤ _ := by linarith only [four, nn]
  · exact mul_le_mul_of_nonneg_right (by linarith only [eight]) ht.le
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right eight ht.le)

private theorem maskBound_scaled (ht : 0 < D.t) (ht' : D.t ≤ 1) (hm' : m ≤ W.degree)
    (hb : 0 ≤ b) (hb' : b ≤ B * W.degree) :
    D.maskBound W b m * D.t ^ 2 ≤ 2 * W.budgetConstant * (B + 2) := by
  have pos := W.positive
  have nn := W.budget_nn
  have base := (mul_le_of_le_one_right hb (pow_le_one₀ ht.le ht' (n := 2))).trans hb'
  calc
    _ = 2 * W.budgetConstant / W.degree * (b * D.t ^ 2 + 2 * m) := by
      unfold maskBound
      rw [mul_assoc, add_mul, div_mul_cancel₀ _ (by positivity)]
    _ ≤ 2 * W.budgetConstant / W.degree * ((B + 2) * W.degree) :=
      mul_le_mul_of_nonneg_left (by linarith only [base, hm']) (by positivity)
    _ = _ := by field_simp

theorem score_scale (ht : 0 < D.t) (ht' : D.t ≤ 1) (scale : W.degree * D.t ^ 16 = 1)
    (hm : 0 ≤ m) (hm' : m ≤ W.degree) (hb : 0 ≤ b) (hb' : b ≤ B * W.degree) :
    0 ≤ 2 / W.degree ∧ 0 ≤ 4 * W.budgetConstant ∧
    4 * W.budgetConstant ≤ priceScale W.budgetConstant B ∧
    2 / W.degree ≤ priceScale W.budgetConstant B * D.t ∧
    2 / W.degree * D.maskBound W b m ^ 2 ≤ priceScale W.budgetConstant B * D.t := by
  have pos := W.positive
  have nn := W.budget_nn
  obtain ⟨eight, four, square⟩ := priceScale_ge nn B
  have eq : 2 / W.degree = 2 * D.t ^ 16 := by
    rw [div_eq_iff pos.ne', mul_assoc, mul_comm (D.t ^ 16), scale, mul_one]
  have drop (n : ℕ) (hn : 1 ≤ n) : D.t ^ n ≤ D.t := by
    simpa only [pow_one] using pow_le_pow_of_le_one ht.le ht' hn
  refine ⟨by positivity, by positivity, four, ?_, ?_⟩
  · rw [eq]
    exact mul_le_mul (by linarith only [eight]) (drop 16 (by decide)) (by positivity)
      (by linarith only [eight])
  · have row := D.maskBound_scaled W B ht ht' hm' hb hb'
    have rowNN : 0 ≤ D.maskBound W b m * D.t ^ 2 := by
      unfold maskBound
      positivity
    calc
      _ = (2 * (D.maskBound W b m * D.t ^ 2) ^ 2) * D.t ^ 12 := by rw [eq]; ring
      _ ≤ priceScale W.budgetConstant B * D.t := by
        exact mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rowNN row 2)
          (by norm_num : (0 : ℝ) ≤ 2)).trans square) (drop 12 (by decide)) (by positivity)
          (by linarith only [eight])

end
end TotalColoring.Selection.ContactData
