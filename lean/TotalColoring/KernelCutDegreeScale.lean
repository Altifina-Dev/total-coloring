import TotalColoring.KernelCutDegree

/-! A degree threshold for absorbing the errors in the cut comparison
on the full window of the stage estimates. -/

namespace TotalColoring.Host.Parts

open Split Stages

theorem jump_cut_scale (L γ β : ℝ) (lp : 1 ≤ L) (gp : 0 < γ) (bp : 0 < β) :
    ∃ D : ℕ, ∀ d ≥ D, (5 + 46 * err d) * (window L d : ℝ) ≤ γ * β * d ^ 2 / 2 := by
  let C := 102 * L / (γ * β)
  have lp' := zero_lt_one.trans_le lp
  have cp : 0 < C := by unfold C; positivity
  refine ⟨max 1 ⌈C ^ 4⌉₊, ?_⟩
  intro d hd
  obtain ⟨one, big⟩ := max_le_iff.mp hd
  have one' : (1 : ℝ) ≤ d := by exact_mod_cast one
  have dp := zero_lt_one.trans_le one'
  have high : C ^ 4 ≤ (d : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr big)
  have space : C ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := by
    calc
      C = (C ^ 4) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast_mul cp.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) high (by norm_num)
  have en : 1 ≤ err d := Real.one_le_rpow one' (by norm_num)
  have bound : C * err d ≤ d := by
    refine (mul_le_mul_of_nonneg_right space (zero_le_one.trans en)).trans_eq ?_
    rw [err, ← Real.rpow_add dp, show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num, Real.rpow_one]
  rw [show C = _ from (rfl : C = 102 * L / (γ * β)), div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos gp bp)] at bound
  have size : (window L d : ℝ) ≤ L * d := Nat.floor_le (by positivity)
  have nonneg : 0 ≤ err d := zero_le_one.trans en
  calc
    _ ≤ 51 * err d * (L * d) :=
      mul_le_mul (by linarith only [en]) size (by positivity) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right bound dp.le]

end TotalColoring.Host.Parts
