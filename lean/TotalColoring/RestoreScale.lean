import TotalColoring.RestoreRate
import TotalColoring.RestoreScalePowers

/-! A common large-degree threshold for the restoration tests,
the cumulative number of changes and the remaining degree. -/

namespace TotalColoring.Restore

open Real Split

private theorem scaled_rate {d N r : ℕ} {c γ : ℝ} (cp : 0 < c) (gp : 0 < γ)
    (dp : (0 : ℝ) < d) (dn : d ≤ N) (cr : c * r ≤ d) (ce : c * err d ≤ d) :
    c * rate d N r γ ≤ 54 / γ := by
  have main : (r : ℝ) * (d / (N : ℝ)) ≤ r := by
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (div_le_one_of_le₀ (Nat.cast_le.mpr dn) (Nat.cast_nonneg _))
  have small : c * ((r : ℝ) * (d / (N : ℝ)) + 17 * err d) ≤ 18 * d := by
    linarith only [cr, ce, mul_le_mul_of_nonneg_left main cp.le]
  rw [rate, ← mul_div_assoc, div_le_div_iff₀ (by positivity) gp]
  linarith only [mul_le_mul_of_nonneg_right small gp.le]

theorem scale (L γ : ℝ) (lp : 0 < L) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ N r : ℕ, d ≤ N → (N : ℝ) ≤ L * d → r ≤ d →
      (r : ℝ) * (Real.log d) ^ 6 ≤ d →
      1 ≤ err d ∧ rate d N r γ ≤ err d ∧
      1001 * (N : ℝ) * rate d N r γ + err d ≤ d ∧
      (3 * (Real.log d) ^ 6 + 1) * (23 * err d) ≤ (d : ℝ) ^ ((4 : ℝ) / 5) ∧
      (d : ℝ) ^ ((4 : ℝ) / 5) + 2 * err d ≤ γ * d / 6 := by
  let c := max 2 (max (54 / γ) (2002 * L * (54 / γ)))
  have two : 2 ≤ c := le_max_left _ _
  have cp : 0 < c := by linarith only [two]
  have first : 54 / γ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have second : 2002 * L * (54 / γ) ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨D, ready⟩ := scale_powers c two
  refine ⟨D, ?_⟩
  intro d hd N r dn size _ slots
  obtain ⟨dp, one, log6, ce, power, total⟩ := ready d hd
  have cr : c * r ≤ d :=
    (mul_le_mul_of_nonneg_right log6 (Nat.cast_nonneg r)).trans (by rwa [mul_comm])
  have bound := scaled_rate cp gp dp dn cr ce
  have unit : rate d N r γ ≤ 1 := by
    apply le_of_mul_le_mul_left _ cp
    rw [mul_one]
    exact bound.trans first
  refine ⟨one, unit.trans one, ?_, total, ?_⟩
  · have small : 2002 * L * rate d N r γ ≤ 1 := by
      apply le_of_mul_le_mul_left _ cp
      linarith only [second, mul_le_mul_of_nonneg_left bound (show 0 ≤ 2002 * L by positivity)]
    have half := mul_le_mul_of_nonneg_right small dp.le
    have room := mul_le_mul_of_nonneg_right size (rate_nonneg d N r gp)
    have en := zero_le_one.trans one
    linarith only [ce, half, room, mul_le_mul_of_nonneg_right two en]
  · have spread : 18 ≤ c * γ := by linarith only [(div_le_iff₀ gp).mp first]
    have sum : c * ((d : ℝ) ^ ((4 : ℝ) / 5) + 2 * err d) ≤ 3 * d := by
      linarith only [ce, power]
    have nn : 0 ≤ (d : ℝ) ^ ((4 : ℝ) / 5) + 2 * err d := by unfold err; positivity
    linarith only [mul_le_mul_of_nonneg_right spread nn, mul_le_mul_of_nonneg_right sum gp.le]

end TotalColoring.Restore
