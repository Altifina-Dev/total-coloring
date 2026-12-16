import MultiBalance.Estimates

/-! Scale requirements for Lemma 14.6. For fixed preceding choices
one threshold works for all orders and all early palette sizes
at least half the degree. -/

namespace MultiTotal.GroupBalance

structure Scale (N d : ℕ) (γ η a : ℝ) : Prop where
  pos : 1 ≤ d
  room : (1100+4100/γ)+(100+100/γ)/N ≤ (d:ℝ)^((1:ℝ)/3)
  ungrouped : 4*η*d/γ + 4*(d:ℝ)^((4:ℝ)/5) < (d:ℝ)/2
  grouped : 5*a*d < (d:ℝ)/2

theorem scale (N : ℕ) (γ η a : ℝ) (tiny : 4*η/γ < 1/4) (low : 5*a < 1/2) :
    ∃ D : ℕ, ∀ d ≥ D, Scale N d γ η a := by
  obtain ⟨M,gt⟩ := exists_nat_gt ((1100+4100/γ)+(100+100/γ)/N)
  refine ⟨max (M^3) (16^5),?_⟩
  intro d hd
  obtain ⟨hm,h16⟩ := max_le_iff.mp hd
  have high : (16 : ℝ) ^ 5 ≤ d := by exact_mod_cast h16
  have dp : (0 : ℝ) < d := lt_of_lt_of_le (by norm_num) high
  refine ⟨by omega,?_,?_,?_⟩
  · refine gt.le.trans ?_
    calc
      (M:ℝ) = ((M:ℝ)^3)^((1:ℝ)/3) := by
        rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (M:ℝ))]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by norm_num)
  · have base : 16 ≤ (d : ℝ) ^ ((1 : ℝ) / 5) := by
      calc
        (16 : ℝ) = (16 ^ 5 : ℝ) ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 16)]
          norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) high (by norm_num)
    have tail : 16 * (d : ℝ) ^ ((4 : ℝ) / 5) ≤ d := by
      refine (mul_le_mul_of_nonneg_right base (Real.rpow_nonneg dp.le _)).trans_eq ?_
      rw [← Real.rpow_add dp,show (1:ℝ)/5 + 4/5 = 1 by norm_num,Real.rpow_one]
    rw [mul_div_right_comm]
    linarith only [mul_lt_mul_of_pos_right tiny dp,tail]
  · linarith only [mul_lt_mul_of_pos_right low dp]

end MultiTotal.GroupBalance
