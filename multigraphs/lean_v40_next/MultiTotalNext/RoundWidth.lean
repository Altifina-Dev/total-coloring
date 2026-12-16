import TotalColoring.RoundWidth
import Mathlib.Algebra.Order.Floor.Ring

/-! The stage width uses the actual ceiling in v40, Section 7.
The exponential estimate sharpens the one in v66 RoundWidth. -/

namespace MultiTotal.Stage

open Real
noncomputable section

def ticks (d : ℕ) := ⌈(Real.log d) ^ 6⌉₊

structure Width (d j : ℕ) : Prop where
  dp : 0 < d
  large : 10 ≤ (ticks d : ℝ)
  even : Even (2 ^ j : ℕ)
  small : 2 ^ j ≤ d
  upper : ((2 ^ j : ℕ) : ℝ) * ticks d ≤ d
  lower : (d : ℝ) < 2 * ((2 ^ j : ℕ) : ℝ) * ticks d

variable {d j : ℕ}

theorem Width.logs (h : Width d j) :
    ((2 ^ j : ℕ) : ℝ) * (Real.log d) ^ 6 ≤ d :=
  (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)).trans h.upper

theorem Width.stages (h : Width d j) (l : ℕ) (limit : l * 2 ^ j ≤ d) :
    l + 1 ≤ 2 * ticks d + 1 := by
  have cap : (l : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ d := by exact_mod_cast limit
  have le : (l : ℝ) ≤ 2 * ticks d := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) by positivity)
    linarith only [cap, h.lower]
  exact Nat.succ_le_succ (by exact_mod_cast le)

private theorem compare {x : ℝ} (large : 144 ≤ x) : 64 * x ^ 6 ≤ exp x := by
  have xn : 0 ≤ x := by linarith
  have step : 2 * x ≤ exp (x / 6) := by
    refine le_trans ?_ (quadratic_le_exp_of_nonneg (div_nonneg xn (by norm_num)))
    linarith only [xn, mul_le_mul_of_nonneg_right large xn]
  calc
    _ = (2 * x) ^ 6 := by ring
    _ ≤ exp (x / 6) ^ 6 := pow_le_pow_left₀ (by positivity) step _
    _ = exp x := by rw [← exp_nat_mul, show ((6 : ℕ) : ℝ) * (x / 6) = x by push_cast; ring]

theorem width : ∃ D : ℕ, ∀ d ≥ D, ∃ j, Width d j := by
  obtain ⟨D, big⟩ := exists_nat_ge (exp 144)
  refine ⟨D, ?_⟩
  intro d hd
  have ed : exp 144 ≤ d := big.trans (Nat.cast_le.mpr hd)
  have dp := (exp_pos _).trans_le ed
  have large : 144 ≤ log d := by
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log dp]
  have low : 10 ≤ log d ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 144) large 6
    linarith only [this]
  have high : 64 * log d ^ 6 ≤ d := (compare large).trans_eq (exp_log dp)
  have low' : 10 ≤ (ticks d : ℝ) := low.trans (Nat.le_ceil _)
  have high' : 2 * (ticks d : ℝ) ≤ d := by
    have ceil : (ticks d : ℝ) < log d ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [low, high, ceil]
  have pos : 0 < (ticks d : ℝ) := by linarith only [low']
  have room : 1 ≤ (d : ℝ) / ticks d := (one_le_div pos).mpr (by linarith only [high', pos])
  obtain ⟨j, fits, next⟩ := exists_nat_pow_near room (by norm_num : (1 : ℝ) < 2)
  have upper := (le_div_iff₀ pos).mp fits
  have cap : (2 : ℝ) ^ j ≤ d :=
    (le_mul_of_one_le_right (pow_nonneg (by norm_num) _) (by linarith only [low'] :
      (1 : ℝ) ≤ ticks d)).trans upper
  rw [pow_succ' (2 : ℝ) j] at next
  have lower := (div_lt_iff₀ pos).mp next
  refine ⟨j, by exact_mod_cast dp, low', ?_, by exact_mod_cast cap,
    by push_cast; exact upper, by push_cast; exact lower⟩
  cases j with
  | zero =>
    rw [pow_zero] at lower
    linarith only [lower, high']
  | succ j =>
    rw [pow_succ, Nat.mul_two]
    exact ⟨_, rfl⟩

end
end MultiTotal.Stage
