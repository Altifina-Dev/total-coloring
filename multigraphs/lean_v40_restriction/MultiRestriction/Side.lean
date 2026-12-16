import MultiTransition.LogPowers

/-! Side discrepancies after restriction to one copy. -/

namespace MultiTotal.Restriction

open Filter

private theorem side_shift {N t d L Z : ℕ} {η w : ℝ} (np : 8 ≤ N) (ep : 0 < η)
    (degree : 0 < (d:ℝ)) (td : t ≤ d) (zl : Z ≤ L) (we : w ≤ η)
    (size : (L:ℝ)-Z ≤ w*d+2) :
    0 ≤ t*((L:ℝ)/((N*d:ℕ):ℝ)) - t*((Z:ℝ)/((N*d:ℕ):ℝ)) ∧
    t*((L:ℝ)/((N*d:ℕ):ℝ)) - t*((Z:ℝ)/((N*d:ℕ):ℝ)) ≤ η*d/2+1 := by
  have two : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have nr : 0 < (N:ℝ) := by linarith only [two]
  have nn : 0 ≤ (L:ℝ)-Z := sub_nonneg.mpr (Nat.cast_le.mpr zl)
  rw [← mul_sub,← sub_div,Nat.cast_mul]
  refine ⟨by positivity,?_⟩
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr td) (by positivity)).trans ?_
  rw [← div_div,mul_comm,div_mul_cancel₀ _ degree.ne',div_le_iff₀ nr]
  have bound := mul_le_mul_of_nonneg_left two (show 0 ≤ η*d/2+1 by positivity)
  linarith only [bound,size,mul_le_mul_of_nonneg_right we degree.le]

theorem side_threshold (N : ℕ) {η δ : ℝ} (np : 8 ≤ N) (ep : 0 < η) (dp : 0 < δ)
    (one : δ ≤ 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ t L Z : ℕ, t ≤ d → Z ≤ L → ∀ w : ℝ, w ≤ η →
      (L:ℝ)-Z ≤ w*d+2 → ∀ u v x y : ℝ,
      |(u-t*((L:ℝ)/((N*d:ℕ):ℝ)))-(v-t*((Z:ℝ)/((N*d:ℕ):ℝ)))| ≤
        t*w/δ+(d:ℝ)^((4:ℝ)/5) →
      0 ≤ x-u → x-u ≤ 2002*(N:ℝ)*(d:ℝ)^((7:ℝ)/8) →
      0 ≤ y-v → y-v ≤ 2002*(N:ℝ)*(d:ℝ)^((7:ℝ)/8) →
      |x-y| ≤ 2*η*d/δ+2*(d:ℝ)^((4:ℝ)/5) := by
  have nr : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1,
    Transition.fixed_cost (by norm_num : (7:ℝ)/8 < 1)
      (show 0 < 2002*(N:ℝ) by positivity) (show 0 < η/2 by positivity)] with d high fee
  rw [Real.rpow_one] at fee
  intro t L Z td zl w we size u v x y error xlo xhi ylo yhi
  have degree := (Nat.cast_pos (α := ℝ)).mpr (show 0 < d from high)
  have room : 1 ≤ (d:ℝ)^((4:ℝ)/5) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr high) (by norm_num)
  obtain ⟨shiftlo,shifthi⟩ := side_shift np ep degree td zl we size
  have term : t*w/δ ≤ η*d/δ := by
    refine div_le_div_of_nonneg_right ?_ dp.le
    refine (mul_le_mul_of_nonneg_left we (Nat.cast_nonneg t)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr td) ep.le
  have gap : η*(d:ℝ) ≤ η*d/δ := (le_div_iff₀ dp).mpr
    (mul_le_of_le_one_right (by positivity) one)
  rw [abs_le] at error
  rw [abs_le,mul_assoc (2:ℝ) η,mul_div_assoc (2:ℝ)]
  constructor
  · linarith only [error.1,shiftlo,term,xlo,yhi,fee,gap,room,mul_nonneg ep.le degree.le]
  · linarith only [error.2,shifthi,term,xhi,ylo,fee,gap,room]

end MultiTotal.Restriction
