import TotalColoring.RoundGeometric
import Mathlib.Analysis.Real.Sqrt

/-! Error invariants for the unnormalised miss and edge counts.
Halving a list divides both its inherited and its new error by two. -/

namespace TotalColoring.Round

private theorem halve {k : ℕ} {x y z a b c : ℝ}
    (old : |y - ((2 * k : ℕ) : ℝ) * z| ≤ ((2 * k : ℕ) : ℝ) + a)
    (step : |2 * x - y| ≤ b) (budget : a + b ≤ 2 * c) :
    |x - (k : ℝ) * z| ≤ (k : ℝ) + c := by
  rw [Nat.cast_mul, Nat.cast_ofNat] at old
  obtain ⟨lo, hi⟩ := abs_le.mp old
  obtain ⟨left, right⟩ := abs_le.mp step
  exact abs_le.mpr ⟨by linarith only [lo, left, budget], by linarith only [hi, right, budget]⟩

theorem miss_step {d k : ℕ} (dp : 0 < d) (kp : 0 < k) {x y z : ℝ}
    (old : |y - ((2 * k : ℕ) : ℝ) * z| ≤ ((2 * k : ℕ) : ℝ) + 16 * Split.err (d * (2 * k)))
    (step : |2 * x - y| ≤ 3 * Split.err (d * (2 * k))) :
    |x - (k : ℝ) * z| ≤ (k : ℝ) + 16 * Split.err (d * k) := by
  apply halve old step
  rw [Nat.mul_left_comm d 2 k]
  linarith only [err_sum (Nat.mul_pos dp kp)]

theorem edge_step {d k : ℕ} (dp : 0 < d) (kp : 0 < k) {x y z L t : ℝ} (nn : 0 ≤ t)
    (old : |y - ((2 * k : ℕ) : ℝ) * z| ≤ ((2 * k : ℕ) : ℝ) +
      (20 / 3) * Real.sqrt L * eighth (d * (2 * k)) * t)
    (step : |2 * x - y| ≤ (3 / 5) * Real.sqrt L * eighth (d * (2 * k)) * t) :
    |x - (k : ℝ) * z| ≤ (k : ℝ) + (20 / 3) * Real.sqrt L * eighth (d * k) * t := by
  apply halve old step
  rw [Nat.mul_left_comm d 2 k]
  have budget := mul_le_mul_of_nonneg_right (eighth_sum (Nat.mul_pos dp kp))
    (mul_nonneg (Real.sqrt_nonneg L) nn)
  linarith only [budget]

theorem reserve (L : ℝ) (pos : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, 1 ≤ Split.err d ∧ 1 + 16 * Split.err d ≤ 999 * d ∧
      3 ≤ Real.sqrt L * eighth d := by
  obtain ⟨D, large⟩ := exists_nat_gt (max 1 ((3 / Real.sqrt L) ^ 2))
  refine ⟨D, ?_⟩
  intro d hd
  obtain ⟨one, big⟩ := max_le_iff.mp (large.le.trans (Nat.cast_le.mpr hd))
  have small : Split.err d ≤ (d : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le one (show (3 : ℝ) / 4 ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one _)
  refine ⟨Real.one_le_rpow one (by norm_num), by linarith only [one, small], ?_⟩
  rw [mul_comm, ← div_le_iff₀ (Real.sqrt_pos.mpr pos)]
  have low := Real.sqrt_le_sqrt big
  rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow (d : ℝ)] at low
  exact low.trans (Real.rpow_le_rpow_of_exponent_le one
    (show (1 : ℝ) / 2 ≤ 7 / 8 by norm_num))

end TotalColoring.Round
