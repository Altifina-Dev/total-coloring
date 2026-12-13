import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale the division quotas backwards from the last palette.
Taking two square roots realizes each fourth root, including the
single quota when there are no division steps. -/

namespace TotalColoring.Divide

theorem quota_le {s : ℝ} (hs : 85 ≤ s) : s ^ 4 + 85 * s ^ 3 ≤ 2 * s ^ 4 := by
  have nn : 0 ≤ s := by linarith only [hs]
  linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ s ^ 3)]

theorem quota_mono {s r : ℝ} (hs : 0 ≤ s) (h : s ≤ r) :
    s ^ 4 + 85 * s ^ 3 ≤ r ^ 4 + 85 * r ^ 3 :=
  add_le_add (pow_le_pow_left₀ hs h 4)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs h 3) (by norm_num))

theorem quota_schedule (k n : ℕ) (hk : 4 * 85 ^ 4 ≤ k) :
    ∃ s : ℕ → ℝ, (∀ i ≤ n, 85 ≤ s i) ∧
      (∀ i < n, 2 * (s (i + 1)) ^ 4 = (s i) ^ 4) ∧
      (s 0) ^ 4 = (k : ℝ) / 4 * 2 ^ n ∧
      (s n) ^ 4 + 85 * (s n) ^ 3 ≤ (k : ℝ) / 2 := by
  let mass (i : ℕ) := (k : ℝ) / 4 * 2 ^ (n - i)
  let s (i : ℕ) := Real.sqrt (Real.sqrt (mass i))
  have power (i : ℕ) : s i ^ 4 = mass i := by
    have nn : 0 ≤ mass i := by unfold mass; positivity
    unfold s
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt nn]
  have low (i : ℕ) : 85 ≤ s i := by
    have bound : 4 * (85 : ℝ) ^ 4 ≤ k := by exact_mod_cast hk
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [← pow_mul, ← pow_mul, show 2 * 2 = 4 by rfl, power]
    exact le_trans (show (85 : ℝ) ^ 4 ≤ k / 4 by linarith only [bound])
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  refine ⟨s, fun i _ => low i, ?_, ?_, ?_⟩
  · intro i hi
    rw [power, power]
    unfold mass
    rw [show n - i = n - (i + 1) + 1 by omega, pow_succ]
    ring
  · simp only [power, mass, Nat.sub_zero]
  · refine (quota_le (low n)).trans_eq ?_
    simp only [power, mass, Nat.sub_self, pow_zero]
    ring

end TotalColoring.Divide
