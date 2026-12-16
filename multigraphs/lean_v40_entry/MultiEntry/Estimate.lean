import MultiFactors.Changes

/-! A reserve test first loses or gains a few names, then the
division changes it, and finally the restriction loses at most one
additional name. The last loss is zero at representatives. -/

namespace MultiTotal.Entry

variable {a b c u t w : ℝ} {D d k : ℕ}

theorem absolute_error (dp : 0 < d) (dk : k ≤ d) (dd : d ≤ D) (close : D ≤ d+1)
    (an : 0 ≤ a) (size : a ≤ D) (prep : |b-a| ≤ w) (remove : |c-u| + w ≤ 4)
    (split : |u - (k:ℝ)/d*b| ≤ t) :
    |c - (k:ℝ)/D*a| ≤ t+5 := by
  have pos := Nat.cast_pos (α := ℝ) |>.mpr dp
  have big := Nat.cast_pos (α := ℝ) |>.mpr (dp.trans_le dd)
  have low := Nat.cast_le (α := ℝ) |>.mpr dd
  have diff : (D:ℝ)-d ≤ 1 := by
    have h : (D:ℝ) ≤ d+1 := by exact_mod_cast close
    linarith only [h]
  have rate : (k:ℝ)/d ≤ 1 := (div_le_one pos).mpr (Nat.cast_le.mpr dk)
  have rn : 0 ≤ (k:ℝ)/d := by positivity
  have one : |(k:ℝ)/d*a - (k:ℝ)/D*a| ≤ 1 := by
    have eq : (k:ℝ)/d*a - (k:ℝ)/D*a = (k:ℝ)/d * ((D:ℝ)-d) * (a/D) := by
      field_simp
    rw [eq,abs_of_nonneg (mul_nonneg (mul_nonneg rn (sub_nonneg.mpr low)) (by positivity))]
    have small := (mul_le_of_le_one_left (sub_nonneg.mpr low) rate).trans diff
    exact (mul_le_of_le_one_left (div_nonneg an big.le) small).trans ((div_le_one big).mpr size)
  have ch : |(k:ℝ)/d*b - (k:ℝ)/d*a| ≤ w := by
    rw [← mul_sub,abs_mul,abs_of_nonneg rn]
    exact (mul_le_of_le_one_left (abs_nonneg _) rate).trans prep
  have tot := (abs_sub_le c u ((k:ℝ)/D*a)).trans (add_le_add le_rfl
    ((abs_sub_le u ((k:ℝ)/d*b) _).trans (add_le_add split
      ((abs_sub_le _ ((k:ℝ)/d*a) _).trans (add_le_add ch one)))))
  linarith only [tot,remove]

end MultiTotal.Entry
