import MultiTransfer.Loads
import TotalColoring.FlowLoadsScale

/-! Scale the two loads by the degree. The direct transfers then
cost at most 20 / (ε γ) per possible start. Counting ordinary steps
requires at most two factors of 100 / γ. -/

namespace MultiTotal.Walk

open Stage
noncomputable section

def visitCoefficient (γ ε : ℝ) (n : ℕ) :=
  2 * 10^8 * (20 / (ε * γ)) + 4 * (n:ℝ) * (2 * 10^8 * (100 / γ))

def insertCoefficient (γ ε : ℝ) (n : ℕ) :=
  2 * (20 / (ε * γ)) + (4 * (100 / γ) + 4 * (n:ℝ) * (2 * 10^8 * (100 / γ)) * (100 / γ))

set_option maxHeartbeats 650000 in
theorem rate_costs {d r : ℕ} {γ ε u : ℝ} (gp : 0 < γ) (ep : 0 < ε)
    (one : (1:ℝ) ≤ d) (rd : r ≤ d) (low : γ*d/5 ≤ u) (n : ℕ) :
    let b := 2 * 10^8 * (d:ℝ)^((1:ℝ)/3)
    let p := 100 / (γ*d)
    (d:ℝ) * visitCost n (10^8) ε u b p ≤ visitCoefficient γ ε n * allowance d ∧
    (d:ℝ) * insertionCost n r (allowance d) ε u b p ≤ insertCoefficient γ ε n * allowance d := by
  intro b p
  have major : 1 ≤ allowance d := (TotalColoring.Host.Parts.allowance_minor one).1
  have minor : (d:ℝ)^((1:ℝ)/3) ≤ allowance d :=
    (TotalColoring.Host.Parts.allowance_minor one).2
  have dp := zero_lt_one.trans_le one
  have up : 0 < u := lt_of_lt_of_le (by positivity) low
  have an := zero_le_one.trans major
  have pn : 0 ≤ p := by unfold p; positivity
  have cost : (d:ℝ) * (4 / (ε * u)) ≤ 20 / (ε * γ) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos ep up) (mul_pos ep gp)]
    linarith only [mul_le_mul_of_nonneg_left low ep.le]
  have scale : (d:ℝ) * p = 100 / γ := by unfold p; field_simp
  have step : (d:ℝ) * (4 * (n:ℝ) * (b * p)) ≤
      4 * (n:ℝ) * (2 * 10^8 * (100 / γ)) * allowance d := by
    calc
      _ = 4 * (n:ℝ) * (2 * 10^8 * ((d:ℝ) * p)) * (d:ℝ)^((1:ℝ)/3) := by
        unfold b
        ring
      _ ≤ _ := by rw [scale]; exact mul_le_mul_of_nonneg_left minor (by positivity)
  constructor
  · unfold visitCost visitCoefficient
    rw [mul_add, add_mul]
    refine add_le_add ?_ step
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 2 * 10^8)).trans
      (le_mul_of_one_le_right (by positivity) major)
  · unfold insertionCost insertCoefficient
    rw [mul_add, mul_add (d:ℝ), add_mul, add_mul (4 * (100 / γ))]
    refine add_le_add ?_ (add_le_add ?_ ?_)
    · rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 2 * allowance d)).trans_eq ?_
      ring
    · rw [← scale]
      exact le_of_eq (by ring)
    · have rp : (r:ℝ) * p ≤ 100 / γ :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rd) pn).trans_eq scale
      calc
        _ = ((d:ℝ) * (4 * (n:ℝ) * (b * p))) * ((r:ℝ) * p) := by ring
        _ ≤ (4 * (n:ℝ) * (2 * 10^8 * (100 / γ)) * allowance d) * (100 / γ) :=
          mul_le_mul step rp (by positivity) (by positivity)
        _ = _ := by ring

end
end MultiTotal.Walk
