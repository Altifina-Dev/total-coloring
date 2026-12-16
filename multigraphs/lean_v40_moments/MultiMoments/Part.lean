import MultiMoments.TwoPoint
import Mathlib.Probability.ConditionalProbability

/-! Two atoms for the restriction of a probability law to one measurable
part. An atom outside that part can only have zero weight. -/

namespace MultiTotal.Moments

open MeasureTheory
noncomputable section

theorem part {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (f g : A → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (s : Set A)
    (hs : MeasurableSet s) :
    ∃ (a : Bool → A) (p : Bool → ℝ), (∀ b, 0 ≤ p b) ∧ (∑ b, p b) = μ.real s ∧
      (∀ b, a b ∈ s ∨ p b = 0) ∧ (∑ b, p b * f (a b)) = (∫ x in s, f x ∂μ) ∧
      (∫ x in s, g x ∂μ) ≤ ∑ b, p b * g (a b) := by
  by_cases hz : μ s = 0
  · obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    refine ⟨fun _ => x, fun _ => 0, ?_⟩
    simp [measureReal_def, hz, Measure.restrict_eq_zero.mpr hz]
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ s) :=
    ProbabilityTheory.cond_isProbabilityMeasure hz
  have integrable (v : A → ℝ) (hv : Integrable v μ) :
      Integrable v (ProbabilityTheory.cond μ s) :=
    hv.restrict.smul_measure (ENNReal.inv_ne_top.mpr hz)
  have scale (v : A → ℝ) :
      μ.real s * (∫ x, v x ∂ProbabilityTheory.cond μ s) = (∫ x in s, v x ∂μ) := by
    have nz := (measureReal_ne_zero_iff (measure_ne_top μ s)).mpr hz
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    exact mul_inv_cancel_left₀ nz _
  obtain ⟨x, hx, y, hy, t, ht, ht', eq, le⟩ :=
    two_point (ProbabilityTheory.cond μ s) f g (integrable f hf) (integrable g hg) s
      (ProbabilityTheory.ae_cond_mem hs)
  let a : Bool → A := fun b => if b then x else y
  let p : Bool → ℝ := fun b => μ.real s * (if b then t else 1 - t)
  have weight (v : A → ℝ) : (∑ b, p b * v (a b)) =
      μ.real s * (t * v x + (1 - t) * v y) := by
    rw [Fintype.sum_bool, mul_add, ← mul_assoc, ← mul_assoc]
    rfl
  refine ⟨a, p, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    exact mul_nonneg measureReal_nonneg (by split; exact ht; exact sub_nonneg.mpr ht')
  · rw [Fintype.sum_bool]
    change μ.real s * t + μ.real s * (1 - t) = μ.real s
    rw [← mul_add, add_sub_cancel, mul_one]
  · intro b
    cases b
    · exact Or.inl hy
    · exact Or.inl hx
  · rw [weight, eq, scale]
  · rw [weight, ← scale]
    exact mul_le_mul_of_nonneg_left le measureReal_nonneg

end
end MultiTotal.Moments
