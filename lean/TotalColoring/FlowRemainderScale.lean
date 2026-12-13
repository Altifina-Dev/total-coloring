import TotalColoring.RoundGeometric
import TotalColoring.RestoreStep

/-! The two errors from the earlier stages and the two changes at a
vertex fit inside the degree reserved on auxiliary edges. -/

namespace TotalColoring.Host.Parts

open Round Restore

noncomputable section

theorem remainder_scale {γ : ℝ} (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, (Real.log d)^2 ≤ eighth d ∧
      2 * Restore.allowance d + 2 * eighth d ≤ γ*d/5 := by
  let C := max 16 (20 / γ)
  have cp : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) (le_max_left _ _)
  obtain ⟨N, high⟩ := exists_nat_ge (C ^ 8)
  refine ⟨max 1 N, ?_⟩
  intro d hd
  obtain ⟨one, big⟩ := max_le_iff.mp hd
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have hp : (1:ℝ) ≤ d := by exact_mod_cast one
  have low : C ≤ (d:ℝ)^((1:ℝ)/8) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity)
      (high.trans (Nat.cast_le.mpr big)) (by norm_num : (0:ℝ) ≤ 1/8))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  obtain ⟨left, right⟩ := max_le_iff.mp low
  constructor
  · have log : Real.log d ≤ 4*(d:ℝ)^((1:ℝ)/4) := by
      rw [Real.rpow_def_of_pos pos]
      linarith only [Real.add_one_le_exp (Real.log d * (1/4))]
    calc
      _ ≤ (4*(d:ℝ)^((1:ℝ)/4))^2 := pow_le_pow_left₀ (Real.log_nonneg hp) log 2
      _ = 16*((d:ℝ)^((1:ℝ)/4)*(d:ℝ)^((1:ℝ)/4)) := by ring
      _ ≤ (d:ℝ)^((1:ℝ)/8)*((d:ℝ)^((1:ℝ)/4)*(d:ℝ)^((1:ℝ)/4)) :=
        mul_le_mul_of_nonneg_right left (by positivity)
      _ ≤ eighth d := by
        rw [← Real.rpow_add pos, ← Real.rpow_add pos]
        exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  · have allow : Restore.allowance d ≤ eighth d :=
      Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
    have paid := mul_le_mul_of_nonneg_right ((div_le_iff₀ gp).mp right)
      (show 0 ≤ eighth d from Real.rpow_nonneg pos.le _)
    rw [mul_comm _ γ, mul_assoc, show (d:ℝ)^((1:ℝ)/8) * eighth d = d by
      rw [eighth, ← Real.rpow_add pos, show (1:ℝ)/8 + 7/8 = 1 by norm_num,
        Real.rpow_one]] at paid
    linarith only [paid, allow]

end
end TotalColoring.Host.Parts
