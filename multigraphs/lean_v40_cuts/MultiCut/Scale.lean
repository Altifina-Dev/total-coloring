import TotalColoring.RestoreScalePowers

/-!
## The error in the reserve cut estimate

The count discrepancy is charged twice, and the degree error once.
The same bound for the cost of the exchanges occurs in all three terms.
-/

namespace MultiTotal.Stage

open Filter TotalColoring.Split

theorem cut_error_nonneg {t γ : ℝ} (tp : 0 < t) (gp : 0 < γ) (d : ℕ) :
    0 ≤ 2 * (23 * err d + 64 * ((Real.log d)^2 / (t * γ))) +
      (6 + 64 * ((Real.log d)^2 / (t * γ))) := by
  unfold err
  positivity

private theorem log_charge (x : ℝ) : x ^ 2 ≤ 3 * x ^ 6 + 1 := by
  by_cases h : x ^ 2 ≤ 1
  · exact h.trans (le_add_of_nonneg_left (by positivity))
  · have cube := pow_le_pow_right₀ (lt_of_not_ge h).le (show (1 : ℕ) ≤ 3 by decide)
    rw [pow_one, ← pow_mul, show (2 : ℕ) * 3 = 6 by decide] at cube
    linarith only [cube, sq_nonneg x]

theorem cut_error_scale {n β w t γ : ℝ} (np : 0 < n) (bp : 0 < β) (wp : 0 < w)
    (tp : 0 < t) (gp : 0 < γ) :
    ∀ᶠ d : ℕ in atTop,
      (2 * (23 * err d + 64 * ((Real.log d)^2 / (t * γ))) +
        (6 + 64 * ((Real.log d)^2 / (t * γ)))) * (1.9 * n * d) ≤ w * β * d^2 := by
  let c := (3 + 192 / (t * γ)) * (1.9 * n) / (w * β)
  obtain ⟨D, large⟩ := TotalColoring.Restore.scale_powers (max 2 c) (le_max_left _ _)
  refine eventually_atTop.mpr ⟨D, ?_⟩
  intro d hd
  obtain ⟨dp, ep, _, _, budget, base⟩ := large d hd
  let P := (d : ℝ) ^ ((4 : ℝ) / 5)
  have pn : 0 ≤ P := Real.rpow_nonneg dp.le _
  have one : 1 ≤ 3 * (Real.log d)^6 + 1 := le_add_of_nonneg_left (by positivity)
  have fee : 23 * err d ≤ P :=
    (le_mul_of_one_le_left (by linarith only [ep]) one).trans base
  have logs : (Real.log d)^2 ≤ P :=
    (log_charge _).trans ((le_mul_of_one_le_right (zero_le_one.trans one)
      (by linarith only [ep])).trans base)
  have bound : 2 * (23 * err d + 64 * ((Real.log d)^2 / (t * γ))) +
      (6 + 64 * ((Real.log d)^2 / (t * γ))) ≤ (3 + 192 / (t * γ)) * P := by
    rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
    linarith only [div_le_div_of_nonneg_right logs (mul_pos tp gp).le, fee, ep]
  have pay : c * P ≤ d :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) pn).trans budget
  unfold c at pay
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos wp bp)] at pay
  calc
    _ ≤ (3 + 192 / (t * γ)) * P * (1.9 * n * d) :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ = (3 + 192 / (t * γ)) * (1.9 * n) * P * d := by ring
    _ ≤ d * (w * β) * (d : ℝ) := mul_le_mul_of_nonneg_right pay dp.le
    _ = _ := by ring

end MultiTotal.Stage
