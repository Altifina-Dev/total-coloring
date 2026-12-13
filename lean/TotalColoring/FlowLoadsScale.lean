import TotalColoring.FlowLoads

/-! A common scale for the two loads. Enlarging the fractional
power in the noninitial visit estimate to four fifths leaves
room for the tests with exponent seven eighths. -/

namespace TotalColoring.Host.Parts

open Restore
noncomputable section

def visitFactor (γ z : ℝ) (n : ℕ) :=
  (6 * 85^4) * (10 / (z * γ)) + 4 * (n : ℝ) * (2 * 85^4 * (5 / γ))

def insertFactor (γ z : ℝ) (n : ℕ) :=
  2 * (10 / (z * γ)) + (4 * (5 / γ) + 4 * (n : ℝ) * (2 * 85^4 * (5 / γ)) * (5 / γ))

variable {γ z : ℝ} {n d r : ℕ}

theorem visitFactor_nn (gp : 0 < γ) (zp : 0 < z) (n : ℕ) :
    0 ≤ visitFactor γ z n := by unfold visitFactor; positivity

theorem insertFactor_nn (gp : 0 < γ) (zp : 0 < z) (n : ℕ) :
    0 ≤ insertFactor γ z n := by unfold insertFactor; positivity

theorem allowance_minor (one : (1:ℝ) ≤ d) :
    1 ≤ allowance d ∧ (d:ℝ)^((1:ℝ)/3) ≤ allowance d :=
  ⟨Real.one_le_rpow one (by norm_num), Real.rpow_le_rpow_of_exponent_le one (by norm_num)⟩

theorem visit_le_scale (gp : 0 < γ) (zp : 0 < z) (one : (1:ℝ) ≤ d) (n : ℕ) :
    (6 * 85^4) * (10 / (z * γ * d)) +
      4 * (n : ℝ) * (2 * 85^4 * (d : ℝ)^((1 : ℝ)/3) * (5 / (γ * d))) ≤
      visitFactor γ z n * allowance d / d := by
  obtain ⟨major, minor⟩ := allowance_minor one
  have dp := zero_lt_one.trans_le one
  unfold visitFactor
  rw [add_mul, add_div]
  refine add_le_add ?_ ?_
  · rw [show (6 * 85^4) * (10 / (z * γ * d)) =
        (6 * 85^4) * (10 / (z * γ)) / d by field_simp]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) major) dp.le
  · have eq : 4 * (n : ℝ) * (2 * 85^4 * (d : ℝ)^((1 : ℝ)/3) * (5 / (γ * d))) =
        4 * (n : ℝ) * (2 * 85^4 * (5 / γ)) * (d : ℝ)^((1 : ℝ)/3) / d := by field_simp
    rw [eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left minor (by positivity)) dp.le

theorem insert_le_scale (gp : 0 < γ) (zp : 0 < z) (one : (1:ℝ) ≤ d) (rd : r ≤ d) (n : ℕ) :
    2 * allowance d * (10 / (z * γ * d)) +
      (4 * (5 / (γ * d)) * allowance d +
        (r : ℝ) * (4 * n * (2 * 85^4 * (d : ℝ)^((1 : ℝ)/3) * (5 / (γ * d))) *
          (5 / (γ * d)))) ≤ insertFactor γ z n * allowance d / d := by
  have minor := (allowance_minor one).2
  have dp := zero_lt_one.trans_le one
  unfold insertFactor
  rw [add_mul, add_div, add_mul, add_div]
  refine add_le_add (le_of_eq (by field_simp)) (add_le_add (le_of_eq (by field_simp)) ?_)
  let C := 4 * (n : ℝ) * (2 * 85^4 * (5 / γ)) * (5 / γ)
  have cost : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ (d : ℝ) * (4 * n * (2 * 85^4 * (d : ℝ)^((1 : ℝ)/3) * (5 / (γ * d))) *
          (5 / (γ * d))) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rd) (by positivity)
    _ = C * (d : ℝ)^((1 : ℝ)/3) / d := by unfold C; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left minor cost) dp.le

end
end TotalColoring.Host.Parts
