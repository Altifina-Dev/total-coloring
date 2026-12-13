import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A logarithmic length cutoff for the even graph division.
Take n to be the ceiling of four natural logarithms of the degree.
Then the ball bound reaches at least d² vertices, while the
concentration exponent is large enough for the connected tests. -/

namespace TotalColoring.Split

open Real

private theorem doubling {d : ℝ} (hd : 0 < d) {n : ℕ} (size : 4 * log d ≤ n) :
    d ^ 2 ≤ (2 : ℝ) ^ n := by
  have two : 1 / 2 ≤ log 2 := by
    have low := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at low
    linarith
  have le : ((2 : ℕ) : ℝ) * log d ≤ (n : ℝ) * log 2 := by
    push_cast
    linarith only [size, mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (α := ℝ) n)]
  have step := Real.exp_le_exp.mpr le
  rwa [exp_nat_mul, exp_nat_mul, exp_log hd, exp_log (by norm_num : (0 : ℝ) < 2)] at step

private theorem fourth_root {x k : ℝ} (large : 500 ^ 2 ≤ x) (low : x ^ 5 ≤ k) :
    ∃ s : ℝ, 1 ≤ s ∧ s ^ 4 = k ∧ 500 * x ^ 2 ≤ s ^ 2 := by
  have xp : 1 ≤ x := by linarith
  have kn : 0 ≤ k := zero_le_one.trans ((one_le_pow₀ xp).trans low)
  let s := √(√k)
  have eq : s ^ 4 = k := by
    unfold s
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt kn]
  have high : 500 * x ^ 2 ≤ s ^ 2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    calc
      _ = 500 ^ 2 * x ^ 4 := by ring
      _ ≤ x * x ^ 4 := mul_le_mul_of_nonneg_right large (by positivity)
      _ = x ^ 5 := by ring
      _ ≤ k := low
      _ = (s ^ 2) ^ 2 := by rw [← pow_mul, show 2 * 2 = 4 by rfl, eq]
  refine ⟨s, le_of_sq_le_sq ?_ (Real.sqrt_nonneg _), eq, high⟩
  linarith only [high, one_le_pow₀ xp (n := 2)]

theorem scale_threshold (a : ℕ) (L : ℝ) (pos : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ k : ℕ, (Real.log d) ^ 5 ≤ k → (k : ℝ) ≤ d →
      ∃ (s : ℝ) (n : ℕ), 4 ≤ d ∧ 1 ≤ s ∧ s ^ 4 = k ∧ (2 : ℝ) * a ≤ s ^ 3 ∧
        0 < n ∧ 4 * n ≤ d ∧ (2 : ℝ) * a * L * d < 2 ^ n ∧
        10 * Real.log d + 2 ≤ s ^ 2 / (2 * (4 * n : ℝ)) := by
  let cutoff : ℝ := 500 ^ 2 + 2 * a + 2 * a * L
  refine ⟨⌈exp cutoff⌉₊, ?_⟩
  intro d hd k low high
  have ed : exp cutoff ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have dp := (exp_pos _).trans_le ed
  have large : cutoff ≤ log d := by
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log dp]
  let x := log d
  have nn : 0 ≤ (2 : ℝ) * a * L := by positivity
  have an := Nat.cast_nonneg (α := ℝ) a
  have big : 500 ^ 2 ≤ x := by unfold x; unfold cutoff at large; linarith only [large, nn, an]
  have xp : 1 ≤ x := by linarith
  have xn := zero_le_one.trans xp
  obtain ⟨s, one, root, budget⟩ := fourth_root big low
  let n := ⌈4 * x⌉₊
  have lower : 4 * x ≤ n := Nat.le_ceil _
  have upper : (n : ℝ) ≤ 5 * x := by
    have step : (n : ℝ) < 4 * x + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [step, xp]
  have np : 0 < (n : ℝ) := by linarith only [lower, xp]
  have fits : 4 * n ≤ d := by
    have le : 4 * (n : ℝ) ≤ d := calc
      _ ≤ 20 * x := by linarith only [upper]
      _ ≤ x ^ 2 := by nlinarith only [big, xn]
      _ ≤ x ^ 5 := pow_le_pow_right₀ xp (by decide)
      _ ≤ k := low
      _ ≤ d := high
    exact_mod_cast le
  have pn : 0 < n := by exact_mod_cast np
  refine ⟨s, n, by omega, one, root, ?_, pn, fits, ?_, ?_⟩
  · have le : 2 * (a : ℝ) ≤ x := by unfold x; unfold cutoff at large; linarith only [large, nn]
    have sq : x ≤ x ^ 2 := by nlinarith only [xp]
    exact (le.trans (sq.trans (by linarith only [budget, sq_nonneg x] : x ^ 2 ≤ s ^ 2))).trans
      (pow_le_pow_right₀ one (by decide))
  · have lt : 2 * (a : ℝ) * L < d := by
      unfold cutoff at large
      linarith only [an, large, Real.log_le_sub_one_of_pos dp]
    refine lt_of_lt_of_le ?_ (doubling dp lower)
    rw [sq]
    exact mul_lt_mul_of_pos_right lt dp
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (12 * x) * (2 * (4 * (5 * x))) := by
        apply mul_le_mul (show 10 * x + 2 ≤ 12 * x by linarith only [xp]) _ (by positivity)
          (by positivity)
        linarith only [upper]
      _ ≤ s ^ 2 := by linarith only [budget, sq_nonneg x]

end TotalColoring.Split
