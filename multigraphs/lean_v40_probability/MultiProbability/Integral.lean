import MultiTotal.Covariance
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
## Coupling two runs on an arbitrary probability space

The first coordinate after the exchange has the original law. Compare
the resulting product with the product from independent runs. Their
difference in absolute value is bounded by the indicator of the event
where the exchange may fail.
-/

namespace MultiTotal.Covariance

open TotalColoring.Selection MeasureTheory
noncomputable section

private theorem unit_integrable {X : Type} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {h : X → ℝ} (hm : Measurable h)
    (bounds : ∀ x, 0 ≤ h x ∧ h x ≤ 1) : Integrable h ν :=
  (integrable_const (1 : ℝ)).mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun x => (bounds x).1) (ae_of_all _ fun x => (bounds x).2)

private theorem compare_integrals {X : Type} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (u v : X → ℝ) (um : Measurable u) (vm : Measurable v)
    (ur : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (vr : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (bad : Set X) (bm : MeasurableSet bad) (agree : ∀ x, x ∉ bad → u x = v x) :
    |(∫ x, u x ∂ν) - (∫ x, v x ∂ν)| ≤ ν.real bad := by
  have cost : Integrable (bad.indicator (1 : X → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator bm
  rw [← integral_sub (unit_integrable um ur) (unit_integrable vm vr),
    ← Real.norm_eq_abs, ← integral_indicator_one (μ := ν) bm]
  refine norm_integral_le_of_norm_le cost (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ bad
  · rw [Set.indicator_of_mem hx, Pi.one_apply, abs_le]
    constructor <;> linarith only [(ur x).1, (ur x).2, (vr x).1, (vr x).2]
  · rw [Set.indicator_of_notMem hx, agree x hx, sub_self, abs_zero]

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem covariance_coupling (e : Ω × Ω → Ω × Ω)
    (pres : MeasurePreserving e (μ.prod μ) (μ.prod μ))
    (f g : Ω → ℝ) (fm : Measurable f) (gm : Measurable g)
    (fr : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (gr : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (bad : Set (Ω × Ω)) (bm : MeasurableSet bad)
    (agree : ∀ z, z ∉ bad → f (e z).1 * g (e z).1 = f z.1 * g z.2) :
    |(∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| ≤ (μ.prod μ).real bad := by
  have first : MeasurePreserving (Prod.fst ∘ e) (μ.prod μ) μ :=
    measurePreserving_fst.comp pres
  have pull := integral_map (f := fun x => f x * g x) first.aemeasurable
    (fm.mul gm).aestronglyMeasurable
  rw [first.map_eq] at pull
  have bounds (x y : Ω) : 0 ≤ f x * g y ∧ f x * g y ≤ 1 :=
    ⟨mul_nonneg (fr x).1 (gr y).1, (mul_le_of_le_one_right (fr x).1 (gr y).2).trans (fr x).2⟩
  rw [pull, ← integral_prod_mul (μ := μ) (ν := μ) f g]
  exact compare_integrals (μ.prod μ) (fun z => f (e z).1 * g (e z).1)
    (fun z => f z.1 * g z.2) ((fm.mul gm).comp first.measurable)
    ((fm.comp measurable_fst).mul (gm.comp measurable_snd))
    (fun z => bounds (e z).1 (e z).1) (fun z => bounds z.1 z.2) bad bm agree

end
end MultiTotal.Covariance
