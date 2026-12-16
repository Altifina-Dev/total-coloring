import MultiRecolor.Host

/-! A common large-degree threshold for all changes at a vertex,
all part totals and all colors. The jump bound m is already fixed. -/

namespace MultiTotal.Stage

open Filter
noncomputable section

structure LateScale (d N m : ℕ) (γ η t : ℝ) : Prop where
  dp : 0 < (d:ℝ)
  two : 2 ≤ (d:ℝ)^((7:ℝ)/8)
  paths : (2*(m:ℝ)+4)*(Real.log d)^2 ≤ (d:ℝ)^((7:ℝ)/8)
  log : (Real.log d)^2 ≤ (d:ℝ)^((7:ℝ)/8)
  old : 3*10^8*(d:ℝ)^((1:ℝ)/3) ≤ (d:ℝ)^((7:ℝ)/8)
  cost : 64*((Real.log d)^2/(t*γ)) ≤ (d:ℝ)^((7:ℝ)/8)
  small : 3*(d:ℝ)^((7:ℝ)/8) ≤ η*d/2
  total : (14*(N:ℝ)+50000/γ)*d + ((N:ℝ)+2)*d*((d:ℝ)^((7:ℝ)/8) + (Real.log d)^2)
    ≤ (d:ℝ)^((19:ℝ)/10)
  pair : 2*allowance d + (d:ℝ)^((7:ℝ)/8) + (Real.log d)^2 + 10 ≤ γ*d/25

private theorem payment (c a b : ℝ) (ab : 1/40 + a ≤ b) :
    ∀ᶠ d : ℕ in atTop, c * (d:ℝ)^a ≤ (d:ℝ)^b := by
  obtain ⟨N,high⟩ := exists_nat_ge ((max c 0) ^ 40)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with d dn one
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have hp : (1:ℝ) ≤ d := Nat.one_le_cast.mpr one
  have low : c ≤ (d:ℝ)^((1:ℝ)/40) := by
    refine le_trans (le_max_left c 0) (le_trans (le_of_eq ?_) (Real.rpow_le_rpow
      (by positivity) (high.trans (Nat.cast_le.mpr dn)) (by norm_num : (0:ℝ) ≤ 1/40)))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  refine (mul_le_mul_of_nonneg_right low (by positivity : 0 ≤ (d:ℝ)^a)).trans ?_
  rw [← Real.rpow_add pos]
  exact Real.rpow_le_rpow_of_exponent_le hp ab

private theorem log_payment (c : ℝ) (cp : 0 ≤ c) :
    ∀ᶠ d : ℕ in atTop, c * (Real.log d)^2 ≤ (d:ℝ)^((7:ℝ)/8) := by
  filter_upwards [eventually_ge_atTop 1, payment (16*c) (1/4+1/4) (7/8)
    (by norm_num)] with d one pay
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have hp : (1:ℝ) ≤ d := Nat.one_le_cast.mpr one
  have up : Real.log d ≤ 4*(d:ℝ)^((1:ℝ)/4) := by
    rw [Real.rpow_def_of_pos pos]
    linarith only [Real.add_one_le_exp (Real.log d * (1/4))]
  calc
    _ ≤ c * (4*(d:ℝ)^((1:ℝ)/4))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hp) up 2) cp
    _ = 16*c * (d:ℝ)^((1:ℝ)/4+1/4) := by rw [Real.rpow_add pos]; ring
    _ ≤ _ := pay

theorem late_scale (N m : ℕ) {γ η t : ℝ} (gp : 0 < γ) (ep : 0 < η) (tp : 0 < t) :
    ∃ D : ℕ, ∀ d ≥ D, LateScale d N m γ η t := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1,
    payment 2 0 (7/8) (by norm_num), log_payment (2*(m:ℝ)+4) (by positivity),
    log_payment 1 (by norm_num), payment (3*10^8) (1/3) (7/8) (by norm_num),
    log_payment (64/(t*γ)) (by positivity), payment (6/η) (7/8) 1 (by norm_num),
    payment (14*(N:ℝ)+50000/γ + ((N:ℝ)+2)*2) (7/8) (9/10) (by norm_num),
    payment (350/γ) (7/8) 1 (by norm_num)] with d one two paths logs old cost small total pair
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have hp : (1:ℝ) ≤ d := Nat.one_le_cast.mpr one
  rw [Real.rpow_zero,mul_one] at two
  rw [one_mul] at logs
  rw [div_mul_eq_mul_div,Real.rpow_one,div_le_iff₀ ep] at small
  rw [div_mul_eq_mul_div,Real.rpow_one,div_le_iff₀ gp] at pair
  refine ⟨pos,two,paths,logs,old,?_,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div] at cost
    rwa [← mul_div_assoc]
  · linarith only [small]
  · rw [show (19:ℝ)/10 = 1+9/10 by norm_num,Real.rpow_add pos,Real.rpow_one]
    have big := mul_le_mul_of_nonneg_left total pos.le
    have low := mul_le_mul_of_nonneg_left (show 1 ≤ (d:ℝ)^((7:ℝ)/8) by linarith only [two])
      (show 0 ≤ (14*(N:ℝ)+50000/γ)*d by positivity)
    linarith only [big,low,mul_le_mul_of_nonneg_left logs
      (show 0 ≤ ((N:ℝ)+2)*d by positivity)]
  · have le : allowance d ≤ (d:ℝ)^((7:ℝ)/8) :=
      Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
    linarith only [le,pair,logs,two]

end
end MultiTotal.Stage
