import TotalColoring.ReserveDegrees

/-! Choose a dyadic reserve, then round the late palette up to a power
of two. A fixed number of final division rounds is available uniformly
once the degree is large. -/

namespace TotalColoring.Flow

noncomputable section

private theorem dyadic_cover {u : ℝ} (one : 1 ≤ u) :
    ∃ e : ℕ, u ≤ (2:ℝ)^e ∧ (2:ℝ)^e < 2*u := by
  obtain ⟨e,low,high⟩ := exists_nat_pow_near one (by norm_num : (1:ℝ) < 2)
  rcases low.eq_or_lt with eq | lt
  · exact ⟨e,eq.ge,by linarith only [one,eq]⟩
  refine ⟨e+1,high.le,?_⟩
  rw [pow_succ']
  exact mul_lt_mul_of_pos_left lt (by norm_num)

theorem palette_reserve {g : ℝ} (gp : 0 < g) (gl : g ≤ 1) :
    ∃ (γ : ℝ) (j : ℕ), g/16 < γ ∧ γ ≤ g/8 ∧ 2 ≤ j ∧ Reserve.share j = γ/4 := by
  obtain ⟨e,low,high⟩ := dyadic_cover ((one_le_div gp).mpr (show g ≤ 8 by linarith))
  rw [div_le_iff₀ gp] at low
  rw [← mul_div_assoc, lt_div_iff₀ gp] at high
  refine ⟨1/(2:ℝ)^e,e+2,?_,?_,by omega,?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith only [high]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [low]
  · rw [Reserve.share, pow_add]
    ring

theorem palette_power {γ : ℝ} (gp : 0 < γ) (l : ℕ) (lp : 1 ≤ l) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ p n : ℕ, p = 2^(n+l) ∧ 2 ≤ p ∧
      γ*d ≤ p ∧ (p:ℝ) < 2*γ*d := by
  obtain ⟨D,large⟩ := exists_nat_ge ((2:ℝ)^l / γ)
  refine ⟨D,?_⟩
  intro d hd
  have start : (2:ℝ)^l ≤ γ*d := by
    rw [mul_comm]
    exact (div_le_iff₀ gp).mp (large.trans (Nat.cast_le.mpr hd))
  have two : (2:ℝ) ≤ 2^l := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) lp
  obtain ⟨e,low,high⟩ := dyadic_cover ((by norm_num : (1:ℝ) ≤ 2).trans (two.trans start))
  have enough : l ≤ e := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    (start.trans low)
  refine ⟨2^e,e-l,?_,?_,?_,?_⟩
  · rw [Nat.sub_add_cancel enough]
  · exact_mod_cast (two.trans (start.trans low))
  · push_cast
    exact low
  · push_cast
    rw [mul_assoc]
    exact high

end
end TotalColoring.Flow
