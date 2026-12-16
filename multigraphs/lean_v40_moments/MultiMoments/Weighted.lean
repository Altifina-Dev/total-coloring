import MultiMoments.Weights

/-! Integration against the four-point law, without assumptions on
measurability of singletons in the ambient space. -/

namespace MultiTotal.Moments

open Finset MeasureTheory
open scoped Classical
noncomputable section

variable {A : Type} [MeasurableSpace A] (a : Four → A) (p : Four → ℝ)
    (pn : ∀ b, 0 ≤ p b)

include pn

theorem weighted_integral (f : A → ℝ) (fm : Measurable f) :
    (∫ x, f x ∂weighted a p) = ∑ b, p b * f (a b) := by
  unfold weighted
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl
    intro b _
    rw [integral_smul_measure, integral_dirac' _ _ fm.stronglyMeasurable,
      ENNReal.toReal_ofReal (pn b), smul_eq_mul]
  · intro b _
    exact (integrable_dirac' fm.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem weighted_prob (pt : ∑ b, p b = 1) : IsProbabilityMeasure (weighted a p) := by
  have one := weighted_integral a p pn (fun _ => 1) measurable_const
  have : (weighted a p Set.univ).toReal = 1 := by
    simpa [Measure.real, pt] using one
  have ne : weighted a p Set.univ ≠ ⊤ := by
    intro h
    rw [h,ENNReal.toReal_top] at this
    exact zero_ne_one this
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_toReal ne, this, ENNReal.ofReal_one]

theorem weighted_real (s : Set A) (hs : MeasurableSet s) :
    (weighted a p).real s = ∑ b, if a b ∈ s then p b else 0 := by
  rw [← integral_indicator_one hs, weighted_integral a p pn (s.indicator 1) (measurable_const.indicator hs)]
  apply sum_congr rfl
  intro b _
  by_cases h : a b ∈ s <;> simp [h]

end
end MultiTotal.Moments
