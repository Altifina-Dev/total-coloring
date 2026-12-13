import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 5. Take the largest dyadic width fitting the degree
budget of one stage. The quadratic lower bound for the exponential
shows that width one already fits when the logarithm is at least 72. -/

namespace TotalColoring.Round

open Real

private theorem sixth_le_exp {x : ℝ} (large : 72 ≤ x) : x ^ 6 ≤ exp x := by
  have xn : 0 ≤ x := by linarith
  have step : x ≤ exp (x / 6) := by
    refine le_trans ?_ (quadratic_le_exp_of_nonneg (div_nonneg xn (by norm_num)))
    linarith only [xn, mul_le_mul_of_nonneg_right large xn]
  calc
    _ ≤ exp (x / 6) ^ 6 := pow_le_pow_left₀ xn step _
    _ = exp x := by rw [← exp_nat_mul, show ((6 : ℕ) : ℝ) * (x / 6) = x by push_cast; ring]

theorem width : ∃ D : ℕ, ∀ d ≥ D, ∃ j : ℕ, 2 ^ j ≤ d ∧
    ((2 ^ j : ℕ) : ℝ) * (Real.log d) ^ 6 ≤ d ∧
    (d : ℝ) < 2 * ((2 ^ j : ℕ) : ℝ) * (Real.log d) ^ 6 := by
  obtain ⟨D, big⟩ := exists_nat_ge (exp 72)
  refine ⟨D, ?_⟩
  intro d hd
  have ed : exp 72 ≤ d := big.trans (Nat.cast_le.mpr hd)
  have dp := (exp_pos _).trans_le ed
  have large : 72 ≤ log d := by
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log dp]
  have low : 1 ≤ log d ^ 6 := one_le_pow₀ (by linarith only [large])
  have high : log d ^ 6 ≤ d := (sixth_le_exp large).trans_eq (exp_log dp)
  have pos := zero_lt_one.trans_le low
  have room : 1 ≤ (d : ℝ) / log d ^ 6 := (one_le_div pos).mpr high
  obtain ⟨j, fits, next⟩ := exists_nat_pow_near room (by norm_num : (1 : ℝ) < 2)
  have le := (le_div_iff₀ pos).mp fits
  have cap : (2 : ℝ) ^ j ≤ d :=
    (le_mul_of_one_le_right (pow_nonneg (by norm_num) _) low).trans le
  rw [pow_succ' (2 : ℝ) j] at next
  refine ⟨j, by exact_mod_cast cap, ?_, ?_⟩
  · push_cast
    exact le
  · push_cast
    exact (div_lt_iff₀ pos).mp next

end TotalColoring.Round
