import MultiMoments.Update
import Mathlib.Tactic.Ring

/-!
## A mixture in one coordinate

Averaging two laws at one coordinate averages their product integrals.
Both integrals use the same function of the selected coordinate.
-/

namespace MultiTotal.Moments

open Function MeasureTheory
open scoped ENNReal
noncomputable section

variable {A : Type} [MeasurableSpace A]

def half (μ ν : Measure A) : Measure A :=
  (2 : ℝ≥0∞)⁻¹ • μ + (2 : ℝ≥0∞)⁻¹ • ν

instance half_prob (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (half μ ν) := by
  constructor
  simp only [half, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem integral_half {μ ν : Measure A} {g : A → ℝ} (hμ : Integrable g μ)
    (hν : Integrable g ν) :
    (∫ x, g x ∂μ) + (∫ x, g x ∂ν) = 2 * ∫ x, g x ∂half μ ν := by
  have fin : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by simp
  rw [half, integral_add_measure (hμ.smul_measure fin) (hν.smul_measure fin)]
  simp only [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem split_half {Q : Type} [Fintype Q] [DecidableEq Q]
    (D : Q → Measure A) [∀ i, IsProbabilityMeasure (D i)] (i : Q)
    (ν : Measure A) [IsProbabilityMeasure ν] {f : (Q → A) → ℝ} {M : ℝ}
    (fm : Measurable f) (fb : ∀ x, |f x| ≤ M) :
    (∫ x, f x ∂Measure.pi D) + (∫ x, f x ∂Measure.pi (update D i ν)) =
      2 * ∫ x, f x ∂Measure.pi (update D i (half (D i) ν)) := by
  rw [slice_self D i fm fb, (slice_result D i ν fm fb).2,
    (slice_result D i (half (D i) ν) fm fb).2]
  exact integral_half (slice_result D i (D i) fm fb).1 (slice_result D i ν fm fb).1

end
end MultiTotal.Moments
