import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! Replacing one coordinate in a product of probability measures.
The functions averaged over the other coordinates stay fixed. -/

namespace MultiTotal.Moments

open Finset MeasureTheory Function
open scoped Classical
noncomputable section

variable {Q A : Type} [Fintype Q] [DecidableEq Q] [MeasurableSpace A]
    (D : Q → Measure A) [∀ i, IsProbabilityMeasure (D i)] (i : Q)
    (ν : Measure A) [IsProbabilityMeasure ν]

omit [Fintype Q] in
theorem prob_update (j : Q) : IsProbabilityMeasure (update D i ν j) := by
  by_cases e : j = i
  · subst j
    rw [update_self]
    infer_instance
  rw [update_of_ne e]
  infer_instance

theorem update_map :
    Measure.pi (update D i ν) = ((Measure.pi D).prod ν).map
      (fun z : (Q → A) × A => update z.1 i z.2) := by
  have := prob_update D i ν
  apply Measure.pi_eq
  intro s sm
  let L : Finset Q := univ.erase i
  have pre : (fun z : (Q → A) × A => update z.1 i z.2) ⁻¹' (Set.univ.pi s) =
      (Set.pi (L : Set Q) s) ×ˢ s i := by
    ext z
    constructor
    · intro h
      constructor
      · intro j hj
        have ne := (mem_erase.mp hj).1
        simpa [update_of_ne ne] using h j (Set.mem_univ _)
      · simpa using h i (Set.mem_univ _)
    · rintro ⟨hl,hi⟩ j _
      by_cases e : j = i
      · subst j
        simpa using hi
      simp only [update_of_ne e]
      exact hl j (mem_erase.mpr ⟨e,mem_univ _⟩)
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi sm), pre,
    Measure.prod_prod, Measure.pi_pi_finset]
  conv_rhs => rw [← prod_erase_mul _ _ (mem_univ i), update_self]
  refine congrArg (· * ν (s i)) (prod_congr rfl ?_)
  intro j hj
  rw [update_of_ne (mem_erase.mp hj).1]

def sliceMean (f : (Q → A) → ℝ) (a : A) :=
  ∫ x, f (update x i a) ∂Measure.pi D

variable {f : (Q → A) → ℝ} {M : ℝ}

theorem bounded_integrable {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {g : X → ℝ} (gm : Measurable g) (gb : ∀ x, |g x| ≤ M) :
    Integrable g μ :=
  Integrable.of_bound gm.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using gb x)

theorem slice_measurable (fm : Measurable f) :
    Measurable (sliceMean D i f) := by
  let T (z : (Q → A) × A) := update z.1 i z.2
  have tm : Measurable T := measurable_update'
  exact (fm.comp tm).stronglyMeasurable.integral_prod_left'.measurable

theorem slice_result (fm : Measurable f) (fb : ∀ x, |f x| ≤ M) :
    Integrable (sliceMean D i f) ν ∧
    (∫ x, f x ∂Measure.pi (update D i ν)) = ∫ a, sliceMean D i f a ∂ν := by
  let T (z : (Q → A) × A) := update z.1 i z.2
  have tm : Measurable T := measurable_update'
  have fi := bounded_integrable ((Measure.pi D).prod ν) (fm.comp tm) (fun z => fb (T z))
  refine ⟨fi.integral_prod_right, ?_⟩
  rw [update_map, integral_map tm.aemeasurable fm.aestronglyMeasurable]
  exact integral_prod_symm (f ∘ T) fi

theorem slice_self (fm : Measurable f) (fb : ∀ x, |f x| ≤ M) :
    (∫ x, f x ∂Measure.pi D) = ∫ a, sliceMean D i f a ∂D i := by
  simpa only [update_eq_self] using (slice_result D i (D i) fm fb).2

end
end MultiTotal.Moments
