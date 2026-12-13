import TotalColoring.FlowLoads

/-! A single charge of order d to the power four fifths covers
the polynomial incidence factor in the transfer tests. -/

namespace TotalColoring.Host.Parts

open Restore

private theorem square_le_two_pow {k : ℕ} (big : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, big using Nat.le_induction with
  | base => decide
  | succ k lo ih =>
    rw [pow_succ 2 k]
    linarith only [lo, ih, Nat.mul_le_mul_right k lo]

theorem visit_incidence_scale {d n k : ℕ} (one : (1:ℝ) ≤ d)
    (huge : 512 * (2*n+1 : ℝ) * allowance d ≤ k) :
    ((2*n+1 : ℝ) * (↑(d+2 : ℕ) + 1)) * (1/2 : ℝ)^k ≤ 1/128 := by
  have dp := zero_lt_one.trans_le one
  have major : 1 ≤ allowance d := Real.one_le_rpow one (by norm_num)
  have nn := zero_le_one.trans major
  have bound : allowance d ≤ k := by
    refine le_trans (le_mul_of_one_le_left nn ?_) huge
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have low : 4 ≤ k := by
    have low' : (4:ℝ) ≤ k := by
      refine le_trans ?_ huge
      exact (show (4:ℝ) ≤ 512 * (2*n+1 : ℝ) by
        linarith only [Nat.cast_nonneg (α := ℝ) n]).trans
        (le_mul_of_one_le_right (by positivity) major)
    exact_mod_cast low'
  have square : (d:ℝ) ≤ allowance d * allowance d := by
    rw [allowance, ← Real.rpow_add dp]
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le one (show (1:ℝ) ≤ 4/5 + 4/5 by norm_num))
  have exp : (k:ℝ)^2 ≤ (2:ℝ)^k := by exact_mod_cast square_le_two_pow low
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul]
  push_cast
  calc
    _ ≤ 512 * (2*n+1 : ℝ) * (d:ℝ) := by
      linarith only [mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ (2*n+1 : ℝ))]
    _ ≤ 512 * (2*n+1 : ℝ) * (allowance d * allowance d) :=
      mul_le_mul_of_nonneg_left square (by positivity)
    _ ≤ (k:ℝ)^2 := by rw [← mul_assoc, sq]; exact mul_le_mul huge bound nn (by positivity)
    _ ≤ _ := exp

theorem visit_growth (c : ℝ) :
    ∃ D : ℕ, ∀ d ≥ D, (1:ℝ) ≤ d ∧ c * allowance d ≤ (d:ℝ)^((7:ℝ)/8) := by
  let C := max 1 c
  have one : 1 ≤ C := le_max_left _ _
  have cp := zero_lt_one.trans_le one
  refine ⟨⌈C^20⌉₊, ?_⟩
  intro d hd
  have large : C^20 ≤ (d:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd)
  have lo : (1:ℝ) ≤ d := (one_le_pow₀ one).trans large
  have paid : c ≤ (d:ℝ)^((1:ℝ)/20) := by
    calc
      _ ≤ C := le_max_right _ _
      _ = (C^20)^((1:ℝ)/20) := by rw [← Real.rpow_natCast_mul cp.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) large (by norm_num)
  have nn : 0 ≤ allowance d := by unfold allowance; positivity
  refine ⟨lo, (mul_le_mul_of_nonneg_right paid nn).trans ?_⟩
  rw [allowance, ← Real.rpow_add (zero_lt_one.trans_le lo)]
  exact Real.rpow_le_rpow_of_exponent_le lo (by norm_num)

end TotalColoring.Host.Parts
