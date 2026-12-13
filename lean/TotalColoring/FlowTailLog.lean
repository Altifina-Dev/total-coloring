import TotalColoring.SelectionRecordBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Section 8. Write t for the logarithm of the reciprocal of β.
A fixed power of t times the square root of β tends to zero.
Here the power twenty-four controls the cube of the contact
threshold. -/

namespace TotalColoring.Flow

open Real Selection
noncomputable section

def tailTheta (w : ℝ) := 1 / (log (1/w^2))^8

private theorem log_twice (w : ℝ) : log (1/w^2) = 2 * log (1/w) := by
  rw [show 1/w^2 = (1/w)^2 by ring, log_pow]
  norm_num

theorem tail_log_small (A B : ℝ) (bp : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℝ, 0 < w → w ≤ c →
      let t := log (1/w^2)
      1 ≤ t ∧ A ≤ t ∧ w*t^24 ≤ B := by
  let T := max 1 (max A (50^25 / B))
  refine ⟨1 / exp T, by positivity, ?_⟩
  intro w wp small
  let t := log (1/w^2)
  have tw : t = 2 * log (1/w) := log_twice w
  have large : T ≤ log (1/w) := by
    apply Real.exp_le_exp.mp
    rw [exp_log (by positivity), le_div_iff₀ wp, mul_comm]
    exact (le_div_iff₀ (exp_pos _)).mp small
  have high : T ≤ t := by linarith only [large, tw, show 1 ≤ T from le_max_left _ _]
  obtain ⟨one, rest⟩ := max_le_iff.mp high
  obtain ⟨a, lower⟩ := max_le_iff.mp rest
  have tp := zero_lt_one.trans_le one
  have power : (t/50)^25 ≤ 1/w := by
    calc
      _ ≤ exp (t/50)^25 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (t/50)]) _
      _ = exp (log (1/w)) := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        linarith only [tw]
      _ = _ := exp_log (by positivity)
  rw [div_pow, div_le_div_iff₀ (by norm_num) wp, one_mul] at power
  refine ⟨one, a, le_of_mul_le_mul_right ?_ tp⟩
  calc
    w*t^24*t = t^25*w := by ring
    _ ≤ 50^25 := power
    _ ≤ B*t := by rw [mul_comm]; exact (div_le_iff₀ bp).mp lower

theorem tail_cost_eq {w : ℝ} (wp : 0 < w) :
    (w^2)^2 / (200 * lambdaBeta ((w^2)^2) (w^2/10000000000000)) = w^16 / 10^32 := by
  unfold lambdaBeta
  field_simp
  ring

end
end TotalColoring.Flow
