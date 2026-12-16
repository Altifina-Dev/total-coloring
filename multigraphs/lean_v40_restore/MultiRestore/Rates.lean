import MultiMain.StageMeans
import Mathlib.Tactic.FieldSimp

/-! Scale the weighted tests by the guaranteed supply at each vertex.
For a group, the pieces contribute at most three times the degree
in additive errors. One more error covers the linear term in the
volume bound. -/

namespace MultiTotal.Restore

open TotalColoring.Split
noncomputable section

def rate (d N q μ : ℕ) (γ : ℝ) : ℝ :=
  3*((q:ℝ)/N + ((μ:ℝ)+1)*(17*err d))/(γ*d)

def groupRate (d N q : ℕ) (γ β : ℝ) : ℝ :=
  3*(β*q/N + 52*err d)/γ

variable {d N q : ℕ} {γ β b : ℝ}

theorem regular_rate (q μ : ℕ) (dp : 0 < d) (np : 0 < N) (gp : 0 < γ)
    (room : γ*d/3 ≤ b) (u : ℕ) :
    ((q:ℝ)/((N:ℝ)*d)*(d*(u:ℝ)) + (d*(u:ℝ)/d + ((μ*u:ℕ):ℝ))*(17*err d))/b ≤
      rate d N q μ γ * u := by
  have bp := (show 0 < γ*d/3 by positivity).trans_le room
  have en : 0 ≤ err d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have nn : 0 ≤ rate d N q μ γ * u := by unfold rate; positivity
  apply (div_le_iff₀ bp).mpr
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left room nn)
  rw [rate,Nat.cast_mul]
  field_simp
  ring

private theorem quota (np : 0 < N) (qd : q ≤ d) : (q:ℝ)/N ≤ d := by
  apply (div_le_iff₀ (by positivity)).mpr
  exact (Nat.cast_le.mpr qd).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ N from np)))

theorem group_rate (dp : 0 < d) (np : 0 < N) (gp : 0 < γ) (qd : q ≤ d)
    (room : γ*d/3 ≤ b) (bn : 0 ≤ β) (bs : β ≤ 1) :
    ((q:ℝ)/((N:ℝ)*d)*(β*(d:ℝ)^2+d) + ((β*(d:ℝ)^2+d)/d+d)*(17*err d))/b ≤
      groupRate d N q γ β := by
  have bp := (show 0 < γ*d/3 by positivity).trans_le room
  have base : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from dp)
  have one : 1 ≤ err d := Real.one_le_rpow base (by norm_num)
  have en := zero_le_one.trans one
  have nn : 0 ≤ groupRate d N q γ β := by unfold groupRate; positivity
  have pay : (q:ℝ)/N ≤ err d * d :=
    (quota np qd).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one)
  have pieces : (β*(d:ℝ)^2+d)/d+d ≤ 3*(d:ℝ) := by
    rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right bs (sq_nonneg (d:ℝ)),
      le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d) base]
  have volume : (q:ℝ)/((N:ℝ)*d)*(β*(d:ℝ)^2+d) = β*q/N*d + (q:ℝ)/N := by
    field_simp
  have scale : groupRate d N q γ β * (γ*d/3) = (β*q/N + 52*err d)*d := by
    unfold groupRate
    field_simp
  apply (div_le_iff₀ bp).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left room nn)
  rw [volume,scale]
  linarith only [pay,mul_le_mul_of_nonneg_right pieces (show 0 ≤ 17*err d by positivity)]

theorem group_cap (dp : 0 < d) (np : 0 < N) (gp : 0 < γ) (qd : q ≤ d)
    (bs : β ≤ 1) :
    groupRate d N q γ β ≤ (159/γ)*d := by
  have base : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from dp)
  have small : err d ≤ d :=
    (Real.rpow_le_rpow_of_exponent_le base (show (3:ℝ)/4 ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one _)
  have main : β*q/N ≤ (d:ℝ) := by
    refine le_trans ?_ (quota np qd)
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) bs)
      (Nat.cast_nonneg _)
  rw [groupRate,div_mul_eq_mul_div,div_le_div_iff_of_pos_right gp]
  linarith only [main,small]

end
end MultiTotal.Restore
