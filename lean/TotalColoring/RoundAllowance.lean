import TotalColoring.RoundGeometric
import Mathlib.Analysis.Real.Sqrt

/-! Write x for the eighth root of d times the list length. The
principal error is bounded by √L times x⁷. The remaining terms are
at most 3x⁶, absorbed once x is at least 15 / √L. -/

namespace TotalColoring.Round

open Real

theorem allowance (m : ℕ) (L : ℝ) (pos : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ k s : ℕ, 0 < k → (s : ℝ) ≤ L * d →
      2 * (m : ℝ) ≤ Split.err (d * k) ∧
      Real.sqrt (2 * ((d * k : ℕ) : ℝ)) + Real.sqrt (s * ((k : ℝ) * Split.err (d * k))) +
        2 * m ≤ 2 * (3 / 5) * Real.sqrt L * eighth (d * k) := by
  let cutoff : ℝ := max 1 (max (2 * (m : ℝ)) (15 / √L))
  obtain ⟨D, large⟩ := exists_nat_gt (cutoff ^ 8)
  refine ⟨D, ?_⟩
  intro d hd k s kp size
  let x := ((d * k : ℕ) : ℝ) ^ ((1 : ℝ) / 8)
  have dn := Nat.cast_nonneg (α := ℝ) (d * k)
  have high : cutoff ≤ x := by
    have le : D ≤ d * k := hd.trans (Nat.le_mul_of_pos_right d kp)
    have root := Real.rpow_le_rpow (by positivity) (large.le.trans (Nat.cast_le.mpr le))
      (show 0 ≤ (1 : ℝ) / 8 by norm_num)
    have cn : 0 ≤ cutoff := zero_le_one.trans (le_max_left _ _)
    rw [← Real.rpow_natCast_mul cn, show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num,
      Real.rpow_one] at root
    exact root
  obtain ⟨one, big⟩ := max_le_iff.mp high
  obtain ⟨mh, lh⟩ := max_le_iff.mp big
  have xn := zero_le_one.trans one
  have degree : ((d * k : ℕ) : ℝ) = x ^ 8 := by
    unfold x
    rw [← Real.rpow_mul_natCast dn]
    norm_num
  have err : Split.err (d * k) = x ^ 6 := by
    unfold Split.err x
    rw [← Real.rpow_mul_natCast dn]
    norm_num
  have target : eighth (d * k) = x ^ 7 := by
    unfold eighth x
    rw [← Real.rpow_mul_natCast dn]
    norm_num
  have cost : 2 * (m : ℝ) ≤ x ^ 6 :=
    mh.trans ((pow_one x).symm.trans_le (pow_le_pow_right₀ one (by decide)))
  have first : Real.sqrt (2 * ((d * k : ℕ) : ℝ)) ≤ 2 * x ^ 6 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), degree]
    linarith only [pow_le_pow_right₀ one (by decide : 8 ≤ 12), pow_nonneg xn 8]
  have second : Real.sqrt (s * ((k : ℝ) * Split.err (d * k))) ≤ √L * x ^ 7 := by
    rw [err]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt pos.le]
    calc
      _ ≤ L * d * ((k : ℝ) * x ^ 6) := mul_le_mul_of_nonneg_right size (by positivity)
      _ = L * ((d * k : ℕ) : ℝ) * x ^ 6 := by push_cast; ring
      _ = _ := by rw [degree]; ring
  have extra := mul_le_mul_of_nonneg_right ((div_le_iff₀ (Real.sqrt_pos.mpr pos)).mp lh)
    (pow_nonneg xn 6)
  exact ⟨cost.trans_eq err.symm, by rw [target]; linarith only [cost, first, second, extra]⟩

end TotalColoring.Round
