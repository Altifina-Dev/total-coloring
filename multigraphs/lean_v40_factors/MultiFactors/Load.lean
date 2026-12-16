import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Passing from normalized counts to the edge weights of Lemma 14.4.
For the signed count, split the error into its discounted discrepancy
and the fraction of the original imbalance charged to misses. -/

namespace MultiTotal.Division

variable {k n x δ D η s b m : ℝ}

private theorem load_le (kp : 0 < k) (one : 1 ≤ n) (xn : 0 ≤ x) :
    ((1-1/n)/k)*x ≤ x/k := by
  have np := zero_lt_one.trans_le one
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_of_le_one_left (div_nonneg xn kp.le)
    (sub_le_self _ (one_div_nonneg.mpr np.le))

theorem load_small (kp : 0 < k) (one : 1 ≤ n) (xn : 0 ≤ x)
    (cap : x/k ≤ min 0.005 (δ/2)) :
    ((1-1/n)/k)*x ≤ min 0.005 (δ/2) :=
  (load_le kp one xn).trans cap

theorem load_balance (kp : 0 < k) (dp : 0 < D) (dn : D ≤ n) (one : 1 ≤ n)
    (en : 0 ≤ η) (gap : |s| ≤ 2*η*D) (near : |x/k-s| ≤ b) (fit : b+2*η ≤ m) :
    |s-((1-1/n)/k)*x| ≤ m := by
  have np := dp.trans_le dn
  have nn : 0 ≤ 1-1/n := sub_nonneg.mpr ((div_le_one np).mpr one)
  have disc : |(1-1/n)*(s-x/k)| ≤ b := by
    rw [abs_mul,abs_of_nonneg nn,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (sub_le_self 1 (one_div_nonneg.mpr np.le))).trans near
  have misses : |s/n| ≤ 2*η := by
    rw [abs_div,abs_of_pos np,div_le_iff₀ np]
    exact gap.trans (mul_le_mul_of_nonneg_left dn (by linarith only [en]))
  rw [show s-((1-1/n)/k)*x = (1-1/n)*(s-x/k)+s/n by field_simp; ring]
  exact (abs_add_le _ _).trans ((add_le_add disc misses).trans fit)

theorem load_virtual (kp : 0 < k) (one : 1 ≤ n) (xn : 0 ≤ x) (xk : x ≤ k)
    (low : 1-δ/2+1/n ≤ x/k) :
    1-δ/2 ≤ ((1-1/n)/k)*x := by
  have np := zero_lt_one.trans_le one
  have cost := mul_le_mul (le_refl (1/n)) ((div_le_one kp).mpr xk)
    (div_nonneg xn kp.le) (one_div_nonneg.mpr np.le)
  rw [div_mul_eq_mul_div,mul_div_assoc,sub_mul,one_mul]
  linarith only [cost,low]

theorem load_sparse (kp : 0 < k) (one : 1 ≤ n) (xn : 0 ≤ x)
    (cap : 2*x ≤ 0.1*k*s) :
    2*((1-1/n)/k)*x ≤ 0.1*s := by
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (load_le kp one xn) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ kp,mul_right_comm]
  exact cap

end MultiTotal.Division
