import TotalColoring.RoundGeometric

/-! For fixed walk length and jump parameter, the transfer charge per
unit of degree tends to zero. The endpoint charge uses the selected rate. -/

namespace TotalColoring.Flow

noncomputable section

open Round

theorem avoid_scale (n : ℕ) {γ δ : ℝ} (gp : 0 < γ) (dp : 0 < δ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ r ≤ d, eighth d +
        (r:ℝ) * (((n:ℝ)+2)*(eighth d*(3/d)) + ((n:ℝ)+1)*(4*eighth d*(5/(γ*d)))) ≤
      δ*d := by
  let C := 1 + ((n:ℝ)+2)*3 + ((n:ℝ)+1)*(4*(5/γ))
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨N, high⟩ := exists_nat_ge ((C / δ) ^ 8)
  refine ⟨max 1 N, ?_⟩
  intro d hd r hr
  obtain ⟨one, big⟩ := max_le_iff.mp hd
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have nn : 0 ≤ eighth d := Real.rpow_nonneg pos.le _
  have low : C / δ ≤ (d:ℝ)^((1:ℝ)/8) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity)
      (high.trans (Nat.cast_le.mpr big)) (by norm_num : (0:ℝ) ≤ 1/8))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have paid := (div_le_iff₀ dp).mp low
  calc
    _ ≤ eighth d + (d:ℝ) * (((n:ℝ)+2)*(eighth d*(3/d)) +
        ((n:ℝ)+1)*(4*eighth d*(5/(γ*d)))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity))
    _ = C * eighth d := by unfold C; field_simp; ring
    _ ≤ (d:ℝ)^((1:ℝ)/8) * δ * eighth d := mul_le_mul_of_nonneg_right paid nn
    _ = δ*d := by
      rw [mul_comm _ δ, mul_assoc, eighth, ← Real.rpow_add pos,
        show (1:ℝ)/8 + 7/8 = 1 by norm_num, Real.rpow_one]

theorem protect_budget {d r : ℕ} {s τ b δ : ℝ} (pos : 0 < d)
    (sp : 0 ≤ s) (sl : s ≤ 2) (tp : 0 ≤ τ) (dp : 0 ≤ δ)
    (rate : s*r/d ≤ 1) (cost : b ≤ δ*d) : s/d*(r*τ+b) ≤ τ + 2*δ := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr pos
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc, div_mul_eq_mul_div]
    exact mul_le_of_le_one_left tp rate
  calc
    _ ≤ s/d*(δ*d) := mul_le_mul_of_nonneg_left cost (by positivity)
    _ = s*δ := by field_simp
    _ ≤ 2*δ := mul_le_mul_of_nonneg_right sl dp

end
end TotalColoring.Flow
