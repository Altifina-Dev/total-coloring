import TotalColoring.FlowDirectCounts

/-! Degree thresholds for exceptional transfers. The vertex and
edge estimates here concern single-edge transfers only. -/

namespace TotalColoring.Host.Parts

theorem direct_scale (z γ κ : ℝ) (zp : 0 < z) (gp : 0 < γ) (kp : 0 < κ) :
    ∃ D : ℕ, ∀ d ≥ D, Restore.allowance d ≤ κ * d / 8 ∧
      (6 * 85^4) * (10 / (z * γ * d)) ≤ 1 / (d:ℝ)^((2:ℝ)/3) ∧
      2 * Restore.allowance d * (10 / (z * γ * d)) ≤ 20 / (z * γ * (d:ℝ)^((1:ℝ)/5)) := by
  let C := (6 * 85^4) * 10 / (z * γ)
  have cp : 0 < C := by unfold C; positivity
  refine ⟨max 1 (max ⌈(8/κ)^5⌉₊ ⌈C^3⌉₊), ?_⟩
  intro d hd
  obtain ⟨one, big⟩ := max_le_iff.mp hd
  obtain ⟨high, wide⟩ := max_le_iff.mp big
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have fifth : 8/κ ≤ (d:ℝ)^((1:ℝ)/5) := by
    calc
      8/κ = ((8/κ)^5)^((1:ℝ)/5) := by
        rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 8/κ)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr high)) (by norm_num)
  have third : C ≤ (d:ℝ)^((1:ℝ)/3) := by
    calc
      C = (C^3)^((1:ℝ)/3) := by
        rw [← Real.rpow_natCast_mul cp.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr wide)) (by norm_num)
  have prod : Restore.allowance d * (d:ℝ)^((1:ℝ)/5) = d := by
    rw [Restore.allowance, ← Real.rpow_add dp, show (4:ℝ)/5 + 1/5 = 1 by norm_num,
      Real.rpow_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ kp] at fifth
    have nn : 0 ≤ Restore.allowance d := by unfold Restore.allowance; positivity
    linarith only [mul_le_mul_of_nonneg_left fifth nn, congrArg (fun t => κ * t) prod]
  · calc
      _ = C / d := by unfold C; field_simp
      _ ≤ (d:ℝ)^((1:ℝ)/3) / d := div_le_div_of_nonneg_right third dp.le
      _ = _ := by
        rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← Real.rpow_add dp,
          show (1:ℝ)/3 + 2/3 = 1 by norm_num, Real.rpow_one]
  · apply le_of_eq
    field_simp
    linarith only [prod]

end TotalColoring.Host.Parts
