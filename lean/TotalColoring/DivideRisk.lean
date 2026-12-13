import TotalColoring.DivideNumbers
import TotalColoring.DivideLocal

/-! Compare the sign tail bound with the asymmetric local lemma
budget. The cardinality t counts slots, whereas k counts signs. -/

namespace TotalColoring.Divide

open Real

theorem fits {s t k : ℝ} (j : ℕ) (hs : 85 ≤ s) (hk : 0 ≤ k) (hle : k ≤ t) :
    2 * exp (-t / (2 * s ^ 2) - s ^ 2 * (j + 1)) ≤
      exp (-(s ^ 2) * (j + 1) / 4) * exp (-(2 * (k * (1 / (20 * s ^ 2))))) := by
  have two : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right two (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  have sp : 0 < s := by linarith
  have small : k / (10 * s ^ 2) ≤ t / (2 * s ^ 2) := by
    refine le_trans (div_le_div_of_nonneg_right hle (by positivity)) ?_
    exact div_le_div_of_nonneg_left (hk.trans hle) (by positivity)
      (by nlinarith [sq_nonneg s])
  have big : 4 ≤ s ^ 2 * (j + 1 : ℝ) :=
    (show 4 ≤ s ^ 2 by nlinarith).trans (le_mul_of_one_le_right (sq_nonneg _)
      (by simp))
  rw [show -(2 * (k * (1 / (20 * s ^ 2)))) = -(k / (10 * s ^ 2)) by ring, neg_div]
  linarith only [small, big]

end TotalColoring.Divide
