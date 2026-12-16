import MultiMoments.Update
import Mathlib.Probability.ConditionalProbability

/-!
## Conditioning one coordinate

Conditioning on a measurable event in the ith coordinate changes only
that marginal. The pushforward identity also applies to a joint variable
on an arbitrary underlying sample space.
-/

namespace MultiTotal.Moments

open Finset MeasureTheory Function
open scoped Classical
noncomputable section

theorem map_condition {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    (μ : Measure Ω) (X : Ω → B) (xm : Measurable X) (s : Set B) (hs : MeasurableSet s) :
    (ProbabilityTheory.cond μ (X ⁻¹' s)).map X = ProbabilityTheory.cond (μ.map X) s := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul,
    Measure.restrict_map xm hs, Measure.map_apply xm hs]
  exact xm.aemeasurable

theorem condition {Q A : Type} [Fintype Q] [DecidableEq Q] [MeasurableSpace A]
    (D : Q → Measure A) [∀ i, IsProbabilityMeasure (D i)] (i : Q)
    (s : Set A) (hs : MeasurableSet s) (pos : D i s ≠ 0) :
    ProbabilityTheory.cond (Measure.pi D) {x | x i ∈ s} =
      Measure.pi (update D i (ProbabilityTheory.cond (D i) s)) := by
  have := ProbabilityTheory.cond_isProbabilityMeasure pos
  have := prob_update D i (ProbabilityTheory.cond (D i) s)
  have test : MeasurableSet {x : Q → A | x i ∈ s} := (measurable_pi_apply i) hs
  have size : Measure.pi D {x | x i ∈ s} = D i s :=
    (measurePreserving_eval D i).measure_preimage hs.nullMeasurableSet
  symm
  apply Measure.pi_eq
  intro t _
  have cut : {x : Q → A | x i ∈ s} ∩ Set.univ.pi t =
      Set.univ.pi (update t i (s ∩ t i)) := by
    ext x
    constructor
    · rintro ⟨hit,box⟩ j _
      by_cases eq : j = i
      · subst j
        rw [update_self]
        exact ⟨hit,box i (Set.mem_univ _)⟩
      rw [update_of_ne eq]
      exact box j (Set.mem_univ _)
    · intro box
      have at_i := box i (Set.mem_univ _)
      rw [update_self] at at_i
      refine ⟨at_i.1,?_⟩
      intro j _
      by_cases eq : j = i
      · subst j
        exact at_i.2
      simpa only [update_of_ne eq] using box j (Set.mem_univ _)
  rw [ProbabilityTheory.cond_apply test,size,cut,Measure.pi_pi]
  conv_lhs => rw [← prod_erase_mul _ _ (mem_univ i),update_self]
  conv_rhs => rw [← prod_erase_mul _ _ (mem_univ i),update_self,ProbabilityTheory.cond_apply hs]
  rw [mul_left_comm]
  refine congrArg (· * ((D i s)⁻¹ * D i (s ∩ t i))) (prod_congr rfl ?_)
  intro j hj
  rw [update_of_ne (mem_erase.mp hj).1,update_of_ne (mem_erase.mp hj).1]

end
end MultiTotal.Moments
