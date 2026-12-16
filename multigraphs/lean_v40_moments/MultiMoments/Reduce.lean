import MultiMoments.Update
import MultiMoments.FourPoint

/-! Quadrature in one coordinate at a time. Two integrals and the
opening probabilities suffice for the transfer of a central moment. -/

namespace MultiTotal.Moments

open Finset MeasureTheory Function
open scoped Classical
noncomputable section

variable {Q A : Type} [Fintype Q] [DecidableEq Q] [MeasurableSpace A]

theorem reduce_laws (D : Q → Measure A) [∀ i, IsProbabilityMeasure (D i)]
    (s : Q → Set A) (sm : ∀ i, MeasurableSet (s i))
    {f g : (Q → A) → ℝ} {M N : ℝ} (fm : Measurable f) (gm : Measurable g)
    (fb : ∀ x, |f x| ≤ M) (gb : ∀ x, |g x| ≤ N) (L : Finset Q) :
    ∃ E : Q → Measure A, (∀ i, IsProbabilityMeasure (E i)) ∧ (∀ i ∈ L, Atomic (E i)) ∧
      (∀ i, (E i).real (s i) = (D i).real (s i)) ∧
      (∫ x, f x ∂Measure.pi E) = (∫ x, f x ∂Measure.pi D) ∧
      (∫ x, g x ∂Measure.pi D) ≤ (∫ x, g x ∂Measure.pi E) := by
  induction L using Finset.induction_on with
  | empty => exact ⟨D, inferInstance, by simp, fun _ => rfl, rfl, le_rfl⟩
  | @insert i L _ ih =>
    obtain ⟨E,pr,atoms,rates,mean,lower⟩ := ih
    obtain ⟨ν,pν,atom,rate,equal,le⟩ := four_point (E i)
      (sliceMean E i f) (sliceMean E i g) (slice_measurable E i fm)
      (slice_measurable E i gm) (slice_result E i (E i) fm fb).1
      (slice_result E i (E i) gm gb).1 (s i) (sm i)
    refine ⟨update E i ν, prob_update E i ν, ?_, ?_, ?_, lower.trans ?_⟩
    · intro j hj
      by_cases ji : j = i
      · subst j
        rw [update_self]
        exact atom
      rw [update_of_ne ji]
      exact atoms j ((mem_insert.mp hj).resolve_left ji)
    · intro j
      by_cases ji : j = i
      · subst j
        rw [update_self, rate, rates]
      rw [update_of_ne ji, rates]
    · rw [(slice_result E i ν fm fb).2, equal, ← slice_self E i fm fb, mean]
    · rw [(slice_result E i ν gm gb).2, slice_self E i gm gb]
      exact le

end
end MultiTotal.Moments
