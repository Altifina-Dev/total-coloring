import TotalColoring.SplitError
import Mathlib.Tactic.Ring

/-! The stage count grows like the sixth power of the logarithm.
Use the seventh power of exp(log d / 140) to absorb that factor
into the difference between exponents 4/5 and 3/4. -/

namespace TotalColoring.Restore

open Real Split

private theorem log_budget {d : ℝ} (pos : 0 < d) (big : 92 * 140 ^ 7 ≤ log d) :
    92 * (log d) ^ 6 ≤ d ^ ((1 : ℝ) / 20) := by
  have nn : 0 ≤ log d := by linarith only [big]
  have low : log d / 140 ≤ exp (log d / 140) := by
    linarith only [Real.add_one_le_exp (log d / 140)]
  calc
    _ ≤ (log d / 140) ^ 7 := by
      linarith only [mul_le_mul_of_nonneg_right big (pow_nonneg nn 6)]
    _ ≤ exp (log d / 140) ^ 7 := pow_le_pow_left₀ (by positivity) low 7
    _ = _ := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos pos]
      congr 1
      push_cast
      ring

theorem scale_powers (c : ℝ) (cp : 2 ≤ c) :
    ∃ D : ℕ, ∀ d ≥ D, (0 : ℝ) < d ∧ 1 ≤ err d ∧ c ≤ (log d) ^ 6 ∧
      c * err d ≤ d ∧ c * (d : ℝ) ^ ((4 : ℝ) / 5) ≤ d ∧
      (3 * (log d) ^ 6 + 1) * (23 * err d) ≤ (d : ℝ) ^ ((4 : ℝ) / 5) := by
  let cutoff := max c (92 * 140 ^ 7)
  refine ⟨⌈exp cutoff⌉₊, ?_⟩
  intro d hd
  have ed : exp cutoff ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd)
  have dp := (exp_pos _).trans_le ed
  have large : cutoff ≤ log d := by
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log dp]
  obtain ⟨cl, big⟩ := max_le_iff.mp large
  have one : (1 : ℝ) ≤ d := by linarith only [Real.log_le_sub_one_of_pos dp, cl, cp]
  have six : c ≤ (log d) ^ 6 := by
    refine cl.trans ((pow_one (log d)).symm.trans_le ?_)
    exact pow_le_pow_right₀ (by linarith only [cl, cp]) (by decide)
  have lb := log_budget dp big
  have cost : c ≤ (d : ℝ) ^ ((1 : ℝ) / 20) := by linarith only [cp, six, lb]
  have power : c * (d : ℝ) ^ ((4 : ℝ) / 5) ≤ d := by
    refine (mul_le_mul_of_nonneg_right cost (Real.rpow_nonneg dp.le _)).trans ?_
    rw [← Real.rpow_add dp]
    exact (Real.rpow_le_rpow_of_exponent_le one (show (1 : ℝ) / 20 + 4 / 5 ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one _)
  have mono : err d ≤ (d : ℝ) ^ ((4 : ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  refine ⟨dp, Real.one_le_rpow one (by norm_num), six,
    (mul_le_mul_of_nonneg_left mono (by linarith only [cp] : 0 ≤ c)).trans power, power, ?_⟩
  have first : (3 * (log d) ^ 6 + 1) * 23 ≤ (d : ℝ) ^ ((1 : ℝ) / 20) := by
    linarith only [cp, six, lb]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right first (Real.rpow_nonneg dp.le _)).trans_eq ?_
  rw [← Real.rpow_add dp, show (1 : ℝ) / 20 + 3 / 4 = 4 / 5 by norm_num]

end TotalColoring.Restore
