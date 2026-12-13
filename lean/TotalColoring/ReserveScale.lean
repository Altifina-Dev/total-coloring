import TotalColoring.SplitError

/-! Scale the reserved factor. Writing d = u⁸ gives err d = u⁶
and log d ≤ 8u. A lower bound on u depending only on the fixed
number of parts and the gap pays for trimming and both gap errors. -/

namespace TotalColoring.Reserve

open Real

theorem scale (j : ℕ) (β : ℝ) (bp : 0 < β) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ t k : ℕ, d ≤ t + 1 → 2 ^ j * k ≤ t → t < 2 ^ j * (k + 2) →
      (Real.log d) ^ 5 ≤ k ∧ 0 < k ∧ 2 * ((2 ^ j : ℕ) : ℝ) ≤ Split.err d / 2 ∧
      44 * Split.err d + 2 * ((2 ^ j : ℕ) : ℝ) + 2 ≤ β / 2 * k := by
  let q := ((2 ^ j : ℕ) : ℝ)
  let cutoff := max 1 (max (4 * q) (max (2 * q * 8 ^ 5) (180 * q / β)))
  have q1 : 1 ≤ q := by unfold q; push_cast; exact one_le_pow₀ (by norm_num)
  have qp := zero_lt_one.trans_le q1
  obtain ⟨D, large⟩ := exists_nat_gt (cutoff ^ 8)
  refine ⟨D, ?_⟩
  intro d hd t k near _ high
  let u := (d : ℝ) ^ ((1 : ℝ) / 8)
  have dn := Nat.cast_nonneg (α := ℝ) d
  have start : cutoff ≤ u := by
    have le := Real.rpow_le_rpow (by positivity) (large.le.trans (Nat.cast_le.mpr hd))
      (show 0 ≤ (1 : ℝ) / 8 by norm_num)
    have nn : 0 ≤ cutoff := zero_le_one.trans (le_max_left _ _)
    rw [← Real.rpow_natCast_mul nn, show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num,
      Real.rpow_one] at le
    exact le
  obtain ⟨one, more⟩ := max_le_iff.mp start
  obtain ⟨four, rest⟩ := max_le_iff.mp more
  obtain ⟨logCost, gapCost⟩ := max_le_iff.mp rest
  have up := zero_lt_one.trans_le one
  have power : (d : ℝ) = u ^ 8 := by
    unfold u
    rw [← Real.rpow_mul_natCast dn]
    norm_num
  have error : Split.err d = u ^ 6 := by
    unfold Split.err u
    rw [← Real.rpow_mul_natCast dn]
    norm_num
  have du : u ≤ (d : ℝ) := by
    rw [power]
    exact (pow_one u).symm.trans_le (pow_le_pow_right₀ one (by decide))
  have split : (d : ℝ) ≤ q * (k + 2 : ℝ) := by
    unfold q
    exact_mod_cast (near.trans high)
  have cover : (d : ℝ) ≤ 2 * q * k := by linarith only [split, four, du]
  have kp : 0 < k := by
    by_contra! h
    have zero : k = 0 := Nat.eq_zero_of_le_zero h
    rw [zero, Nat.cast_zero, mul_zero] at cover
    exact (up.trans_le du).not_ge cover
  have logs : log d ≤ 8 * u := by
    have eq : log u = 1 / 8 * log d := Real.log_rpow (up.trans_le du) _
    linarith only [eq, log_le_sub_one_of_pos up]
  have degree : (log d) ^ 5 ≤ k := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * q)
    refine le_trans ?_ cover
    calc
      _ ≤ 2 * q * (8 * u) ^ 5 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (one.trans du)) logs 5) (by positivity)
      _ = (2 * q * 8 ^ 5) * u ^ 5 := by ring
      _ ≤ u * u ^ 5 := mul_le_mul_of_nonneg_right logCost (pow_nonneg up.le _)
      _ = u ^ 6 := by ring
      _ ≤ _ := (pow_le_pow_right₀ one (by decide : 6 ≤ 8)).trans_eq power.symm
  have trim : 4 * q ≤ Split.err d := by
    rw [error]
    exact four.trans ((pow_one u).symm.trans_le (pow_le_pow_right₀ one (by decide)))
  have paid : 45 * Split.err d ≤ β / 2 * k := by
    have limit : 180 * q * Split.err d ≤ β * d := by
      rw [error, power]
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ bp).mp gapCost) (pow_nonneg up.le 6)
      linarith only [h, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide : 7 ≤ 8)) bp.le]
    apply le_of_mul_le_mul_left _ qp
    linarith only [limit, mul_le_mul_of_nonneg_left cover bp.le]
  refine ⟨degree, kp, ?_, ?_⟩
  · change 2 * q ≤ _
    linarith only [trim]
  · change 44 * Split.err d + 2 * q + 2 ≤ _
    linarith only [q1, trim, paid]

end TotalColoring.Reserve
