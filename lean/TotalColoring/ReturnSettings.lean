import TotalColoring.KernelRich
import TotalColoring.KernelCutDegreeScale

/-! Uniform numerical conditions for the two cut estimates
and the three balancing tests. -/

namespace TotalColoring.Host

open Parts Stages

structure Settings (L γ s ε β m e b l z : ℝ) : Prop where
  height : 1 ≤ L
  gp : 0 < γ
  gl : γ ≤ 1
  sp : 0 < s
  large : 128 < γ * s
  tiny : L/s ≤ 1/100
  exception : 16*(L/s) ≤ z
  width : 1 ≤ l
  wide : 12*l ≤ m
  slope : 5*l*(3+6/γ) ≤ γ*L
  few : e ≤ γ^2/(150*l)
  low : z ≤ γ/(45*m*l)
  pos : 0 < b
  order : 2.5*b ≤ m
  length : 2*m ≤ L
  live : 12*m*(L/s) + 2.5*b ≤ e/2
  ext : 8*b ≤ e/4
  mix : ε ≤ e/4
  gap : 56*b < β*e
  base : 0 < β

variable {L γ s ε β m e b l z : ℝ} (t : Settings L γ s ε β m e b l z)

include t

theorem Settings.enough :
    ∃ D : ℕ, ∀ d ≥ D, TestScale L γ (L/s) ε β m e b (window L d) d ∧
      400000 ≤ γ*d ∧ 40*(L+2) ≤ (L/s)*(γ*d) ∧ 2 ≤ L/s*d ∧
      Restore.allowance d ≤ (d:ℝ)/2 := by
  obtain ⟨A,scale⟩ := jump_cut_scale L γ b t.height t.gp t.pos
  have lp := zero_lt_one.trans_le t.height
  have gp := t.gp
  have sp := t.sp
  have hp := div_pos lp sp
  obtain ⟨B,hB⟩ := exists_nat_ge (400000/γ)
  obtain ⟨C,hC⟩ := exists_nat_ge (40*(L+2)/((L/s)*γ))
  obtain ⟨D,hD⟩ := exists_nat_ge (2/(L/s))
  refine ⟨max (max A B) (max (max C D) 32), ?_⟩
  intro d hd
  simp only [ge_iff_le, max_le_iff] at hd
  obtain ⟨⟨da,db⟩,⟨dc,dd⟩,de⟩ := hd
  have large := (div_le_iff₀ gp).mp (hB.trans (Nat.cast_le.mpr db))
  have room := (div_le_iff₀ (mul_pos hp gp)).mp (hC.trans (Nat.cast_le.mpr dc))
  have high := (div_le_iff₀ hp).mp (hD.trans (Nat.cast_le.mpr dd))
  refine ⟨⟨t.pos,t.order,?_,scale d da,t.length,t.live,t.ext,t.mix,t.gap,t.base⟩,
    by linarith only [large], by linarith only [room], by linarith only [high], ?_⟩
  · intro a ha
    exact Nat.le_floor (ha.trans (mul_le_mul_of_nonneg_right t.length (Nat.cast_nonneg d)))
  have ht : (2:ℝ)^5 ≤ d := by exact_mod_cast (show 2^5 ≤ d from de)
  have dp : 0 < (d:ℝ) := lt_of_lt_of_le (by norm_num) ht
  have grow := Real.rpow_le_rpow (by norm_num) ht (show (0:ℝ) ≤ 1/5 by norm_num)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at grow
  norm_num at grow
  have cmp := mul_le_mul_of_nonneg_left grow (Real.rpow_nonneg dp.le (4/5:ℝ))
  rw [← Real.rpow_add dp, show (4:ℝ)/5 + 1/5 = 1 by norm_num,Real.rpow_one] at cmp
  unfold Restore.allowance
  linarith only [cmp]

end TotalColoring.Host
