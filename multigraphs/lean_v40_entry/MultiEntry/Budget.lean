import MultiFactors.Relative

/-! The leading term comes from the arbitrary set of ordinary
vertices. The remaining terms are linear in the test size. -/

namespace MultiTotal.Entry

open Division TotalColoring.Split

variable {N s d n j i y u : ℕ} {a p b : ℝ}

theorem union_budget (cost : 2*|b| ≤
      2*((3*err d + 5)*y) + 2*(y*(i*a)) + u*a + (2*p + 5*n))
    (cap : 15+2*j*a+a+2*p ≤ 2*err s)
    (an : 0 ≤ a) (pn : 0 ≤ p) (sd : d ≤ s) (np : 0 < n) (eq : n = N*s)
    (few : i ≤ j) (ys : y ≤ n) (us : u ≤ n) :
    |b| ≤ 4*N*(s:ℝ)^((7:ℝ)/4) := by
  have en : 0 ≤ err s := by unfold err; positivity
  have yy : (y:ℝ) ≤ n := Nat.cast_le.mpr ys
  have first := mul_le_mul
    (add_le_add (mul_le_mul_of_nonneg_left (err_mono sd) (by norm_num : (0:ℝ) ≤ 3)) (le_refl 5))
    yy (Nat.cast_nonneg _) (by positivity)
  have second := mul_le_mul yy (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) an)
    (by positivity) (by positivity)
  have third := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr us) an
  have last : p ≤ p*n := le_mul_of_one_le_right pn (by exact_mod_cast np)
  have budget := mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α := ℝ) n)
  have bound : |b| ≤ 4*n*err s := by
    linarith only [cost,first,second,third,last,budget]
  have sp : 0 < s := by
    by_contra! h
    have zero : s = 0 := by omega
    rw [zero,mul_zero] at eq
    omega
  refine bound.trans_eq ?_
  rw [eq,Nat.cast_mul,show (7:ℝ)/4 = 1+3/4 by norm_num,
    Real.rpow_add (Nat.cast_pos.mpr sp),
    Real.rpow_one]
  unfold err
  ring

end MultiTotal.Entry
