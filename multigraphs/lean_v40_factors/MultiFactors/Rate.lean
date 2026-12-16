import MultiSplit.Plan

/-! The induced-edge error survives one trim and all subsequent
halvings. Above a constant times the sixth power of the logarithm,
both the normalized induced-edge error and the error on a single
count fit the same allowance. -/

namespace MultiTotal.Division

open Real TotalColoring.Split

theorem half_rate (m : ℕ) : 19 * err (2*m) ≤ 32 * err m := by
  have factor : 19 * (2:ℝ)^((3:ℝ)/4) ≤ 32 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
    rw [mul_pow,← Real.rpow_mul_natCast (by norm_num),
      show (3:ℝ)/4 * ((4:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  rw [err,Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right factor (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem trim_rate {m k : ℕ} (le : k ≤ 2*m) : 3 * err k ≤ 32 * err m := by
  calc
    _ ≤ 3 * err (2*m) := mul_le_mul_of_nonneg_left (err_mono le) (by norm_num)
    _ ≤ 19 * err (2*m) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ _ := half_rate m

private theorem rate_iff {k : ℕ} (kp : 0 < (k:ℝ)) (ε : ℝ) :
    32 * err k ≤ ε*k ↔ 32 ≤ ε * (k:ℝ)^((1:ℝ)/4) := by
  have product : (k:ℝ)^((1:ℝ)/4) * err k = k := by
    rw [err,← Real.rpow_add kp]
    norm_num
  have ep : 0 < err k := Real.rpow_pos_of_pos kp _
  calc
    _ ↔ 32 * err k ≤ ε * (k:ℝ)^((1:ℝ)/4) * err k := by rw [mul_assoc,product]
    _ ↔ _ := mul_le_mul_iff_left₀ ep

theorem rate_small {m k : ℕ} {ε : ℝ} (kp : 0 < k) (hm : k ≤ m)
    (tiny : 32 * err k ≤ ε*k) : 32 * err m ≤ ε*m := by
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  have le : (k:ℝ) ≤ m := Nat.cast_le.mpr hm
  have ep : 0 < err k := Real.rpow_pos_of_pos pos _
  have good : 0 < ε :=
    pos_of_mul_pos_left ((mul_pos (by norm_num) ep).trans_le tiny) pos.le
  apply (rate_iff (pos.trans_le le) ε).mpr
  exact ((rate_iff pos ε).mp tiny).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pos.le le (by norm_num)) good.le)

theorem rates {z a : ℝ} (zp : 0 < z) (ap : 0 < a) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ m : ℕ, z*(log d)^6 ≤ m →
      32 * err m ≤ (1/(2*log d))*m ∧ 2*a ≤ (1/(2*log d))*m := by
  let cutoff := max 1 (max (64^4/z) (4*a/z))
  refine ⟨⌈exp cutoff⌉₊,?_⟩
  intro d hd m lower
  have ed : exp cutoff ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd)
  have dp := (exp_pos _).trans_le ed
  have high : cutoff ≤ log d := by
    apply exp_le_exp.mp
    rwa [Real.exp_log dp]
  obtain ⟨one,rest⟩ := max_le_iff.mp high
  obtain ⟨power,constant⟩ := max_le_iff.mp rest
  have lp := zero_lt_one.trans_le one
  have den : 0 < 2 * log d := by positivity
  have many : 4*a*log d ≤ m := by
    have le : 4*a/z ≤ (log d)^5 := constant.trans (le_self_pow₀ one (by decide))
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ zp).mp le) lp.le
    linarith only [h,lower]
  have mp : 0 < (m:ℝ) := (mul_pos (mul_pos (by norm_num) ap) lp).trans_le many
  have bound : 64 * log d ≤ (m:ℝ)^((1:ℝ)/4) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    have root : ((m:ℝ)^((1:ℝ)/4))^4 = m := by
      rw [← Real.rpow_mul_natCast mp.le]
      norm_num
    rw [root,mul_pow]
    have le : 64^4/z ≤ (log d)^2 := power.trans (le_self_pow₀ one (by decide))
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ zp).mp le)
      (by positivity : 0 ≤ (log d)^4)
    linarith only [h,lower]
  constructor
  · rw [rate_iff mp,div_mul_eq_mul_div,one_mul,le_div_iff₀ den]
    linarith only [bound]
  · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ den]
    linarith only [many]

end MultiTotal.Division
