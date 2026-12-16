import MultiFactors.Changes

/-! The denominator changes by one in the preliminary step. For a
cut, its old normalized value pays for that change, independently
of how many original copies the cut meets. -/

namespace MultiTotal.Entry

open Division

variable {d : ℕ} {a b c t u η : ℝ}

theorem shift (big : 2 ≤ d) (cost : |b-a| ≤ c) (size : |a| ≤ t*d) :
    |b/((d-1:ℕ):ℝ)-a/d| ≤ (t+c)/((d-1:ℕ):ℝ) := by
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have one : 0 < (d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast big : (1:ℝ) < d)
  have scale : |0-1/(d:ℝ)*a| ≤ t := by
    rw [zero_sub,abs_neg,div_mul_eq_mul_div,one_mul,abs_div,abs_of_pos dp]
    exact (div_le_iff₀ dp).mpr size
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  exact normalized_change one dp scale (by simpa only [sub_zero] using cost)

theorem shift_card (big : 2 ≤ d) {x y : ℕ}
    (cost : |(y:ℝ)-x| ≤ 4) (size : x ≤ d) :
    |(y:ℝ)/((d-1:ℕ):ℝ)-x/d| ≤ 5/((d-1:ℕ):ℝ) := by
  have eq : |(x:ℝ)| ≤ 1*(d:ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _),one_mul]
    exact Nat.cast_le.mpr size
  exact (shift big cost eq).trans_eq (by norm_num)

theorem shift_mass (big : 2 ≤ d) {n : ℕ}
    (cost : |b-a| ≤ 4*n) (ann : 0 ≤ a) (size : a ≤ d*(n:ℝ)) :
    |b/((d-1:ℕ):ℝ)-a/d| ≤ 5/((d-1:ℕ):ℝ)*n := by
  have eq : |a| ≤ (n:ℝ)*d := by rw [abs_of_nonneg ann,mul_comm]; exact size
  exact (shift big cost eq).trans_eq (by ring)

theorem shift_sign (big : 2 ≤ d) (cost : |b-a| ≤ c)
    (size : |a| ≤ 2*η*d^2) :
    |b/((d-1:ℕ):ℝ)-a/d| ≤ (2*η*d+c)/((d-1:ℕ):ℝ) := by
  exact shift big cost (by rw [mul_assoc (2*η),← sq]; exact size)

theorem shift_cut (big : 2 ≤ d) {n : ℕ}
    (cost : |b-a| ≤ n*c) (ann : 0 ≤ a) (en : 0 ≤ η) :
    |b/((d-1:ℕ):ℝ)-a/d| ≤
      n*((2*η*d+c)/((d-1:ℕ):ℝ)) + 5/((d-1:ℕ):ℝ)*(1+a/d) := by
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have size : |a| ≤ a/d*d := by rw [abs_of_nonneg ann,div_mul_cancel₀ _ dp.ne']
  refine (shift big cost size).trans ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith only [show 0 ≤ n*(2*η*d) by positivity, div_nonneg ann dp.le]

end MultiTotal.Entry
