import TotalColoring.SplitError

/-! In the estimates for sums of matching counts, a halving divides
the old error and the new deviation by two. Fourth and eighth powers
give the two required ratio bounds with rational constants. -/

namespace TotalColoring.Round

noncomputable section

def eighth (d : ℕ) := (d : ℝ) ^ ((7 : ℝ) / 8)

theorem err_sum {d : ℕ} (pos : 0 < d) :
    (16 + 3 : ℝ) * Split.err (2 * d) ≤ 2 * 16 * Split.err d := by
  have ratio : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 32 / 19 := by
    apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [← pow_mul, ← pow_mul, ← Real.rpow_mul_natCast (by norm_num),
      show (3 : ℝ) / 4 * ((2 * 2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have dp : (0 : ℝ) < d := by exact_mod_cast pos
  unfold Split.err
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) dp.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [ratio])
    (Real.rpow_pos_of_pos dp _).le

theorem eighth_sum {d : ℕ} (pos : 0 < d) :
    (20 / 3 + 3 / 5 : ℝ) * eighth (2 * d) ≤ 2 * (20 / 3) * eighth d := by
  have ratio : (2 : ℝ) ^ ((7 : ℝ) / 8) ≤ 200 / 109 := by
    apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_sq_le_sq _ (sq_nonneg _)
    apply le_of_sq_le_sq _ (sq_nonneg _)
    simp only [← pow_mul]
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (7 : ℝ) / 8 * ((2 * (2 * 2) : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have dp : (0 : ℝ) < d := by exact_mod_cast pos
  unfold eighth
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) dp.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [ratio])
    (Real.rpow_pos_of_pos dp _).le

theorem err_super (d k : ℕ) (kp : 1 ≤ k) :
    Split.err (d * k) ≤ Split.err d * k := by
  have one : (1 : ℝ) ≤ k := by exact_mod_cast kp
  unfold Split.err
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact (Real.rpow_le_rpow_of_exponent_le one (show (3 : ℝ) / 4 ≤ 1 by norm_num)).trans_eq
    (Real.rpow_one _)

end
end TotalColoring.Round
