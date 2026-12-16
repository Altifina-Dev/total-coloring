import MultiSplit.Plan

/-! Margins for selecting the edges set aside in Lemma 14.2. -/

namespace MultiTotal.Division

variable {p k m : ℕ} {z : ℝ}

theorem a₀_large (p : ℕ) : 3 ≤ a₀ p := by
  unfold a₀
  linarith only [Nat.cast_nonneg (α := ℝ) p]

theorem a₀_nonneg (p : ℕ) : 0 ≤ a₀ p := by linarith only [a₀_large p]

theorem allowance (p : ℕ) (zp : 0 < z) (le : z ≤ 1) :
    2 * a₀ p + a₀ p / z + (2:ℝ)^p + 1 ≤ a₁ p z := by
  have b := a₀_nonneg p
  have pow : (1:ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have expense : a₀ p ≤ a₀ p * 2 ^ p := le_mul_of_one_le_right b pow
  unfold a₁
  rw [le_div_iff₀ zp,add_mul,add_mul,add_mul,div_mul_cancel₀ _ zp.ne',pow_add]
  have low := mul_le_mul_of_nonneg_left le b
  have high := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (2:ℝ)^p)
  linarith only [expense,b,low,high,pow,le]

theorem enough (p : ℕ) (zp : 0 < z) (le : z ≤ 1) : a₀ p ≤ a₁ p z := by
  have b := a₀_nonneg p
  refine le_trans ?_ (allowance p zp le)
  linarith only [b,div_nonneg b zp.le,pow_nonneg (by norm_num : (0:ℝ) ≤ 2) p]

theorem deficit {q h t : ℕ} (kp : 0 < k) (zp : 0 < z)
    (low : b₀ p z ≤ m) (high : m ≤ k - b₀ p z)
    (total : t + q = k) (many : z * k ≤ (q:ℝ))
    (near : |(h:ℝ) - ((m:ℝ)/k) * t| ≤ a₀ p) :
    h ≤ m ∧ m - h ≤ q ∧ |((m-h:ℕ):ℝ) - ((m:ℝ)/k) * q| ≤ a₀ p := by
  have kp' : 0 < (k:ℝ) := by exact_mod_cast kp
  have base : a₀ p + 1 ≤ (b₀ p z:ℝ) * z :=
    (div_le_iff₀ zp).mp (Nat.le_ceil _)
  have bp : 0 < b₀ p z := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at base
    linarith only [base,a₀_nonneg p]
  have step (i : ℕ) (hi : b₀ p z ≤ i) : a₀ p + 1 ≤ ((i:ℝ)/k) * q := by
    calc
      _ ≤ (i:ℝ) * z := base.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) zp.le)
      _ = ((i:ℝ)/k) * (z * k) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left many (by positivity)
  have first := step m low
  have last := step (k-m) (by omega)
  rw [Nat.cast_sub (by omega : m ≤ k),sub_div,div_self kp'.ne',sub_mul,one_mul] at last
  have eq : ((m:ℝ)/k) * t + ((m:ℝ)/k) * q = m := by
    rw [← mul_add,← Nat.cast_add,total,div_mul_cancel₀ _ kp'.ne']
  have a := (abs_le.mp near).1
  have b := (abs_le.mp near).2
  have fit : h ≤ m := by exact_mod_cast (show (h:ℝ) ≤ m by linarith only [eq,b,first])
  have upper : m ≤ q+h := by
    exact_mod_cast (show (m:ℝ) ≤ q+(h:ℝ) by linarith only [eq,a,last])
  refine ⟨fit,by omega,?_⟩
  rw [Nat.cast_sub fit,abs_le]
  constructor <;> linarith only [a,b,eq]

theorem combine {u v a b p s t : ℝ}
    (h : |u - p*a| ≤ s) (k : |v - p*b| ≤ t) :
    |(u+v) - p*(a+b)| ≤ s+t := by
  rw [mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h k)

end MultiTotal.Division
