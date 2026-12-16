import MultiMoments.Weights

/-!
## Arbitrary measurable outcomes of four-point marginals

Expand the product on measurable rectangles, retaining the four labels
at each coordinate even when several labels give the same point. This
identifies integration against the product with the weighted average of
the corresponding finite source. Singletons need not be measurable.
-/

namespace MultiTotal.Moments

open Finset MeasureTheory TotalColoring.Selection
open scoped Classical
noncomputable section

variable {Q A : Type} [Fintype Q] [DecidableEq Q] [MeasurableSpace A]
    (D : Source Q Four) (a : Q → Four → A)

theorem bridge_measure :
    Measure.pi (fun q => weighted (a q) (D.atom q)) =
      ∑ x : Q → Four, (∏ q, ENNReal.ofReal (D.atom q (x q))) •
        Measure.dirac (fun q => a q (x q)) := by
  have probs (q) : IsProbabilityMeasure (weighted (a q) (D.atom q)) := by
    constructor
    rw [weighted,Measure.finsetSum_apply]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => D.nonneg q b),D.total,ENNReal.ofReal_one]
  apply Measure.pi_eq
  intro t ht
  simp only [weighted,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
  rw [Fintype.prod_sum (κ := fun _ => Four) (fun q b =>
    ENNReal.ofReal (D.atom q b) * Measure.dirac (a q b) (t q))]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib]
  apply congrArg (fun z => (∏ q, ENNReal.ofReal (D.atom q (x q))) * z)
  by_cases all : ∀ q, a q (x q) ∈ t q
  · rw [Measure.dirac_apply_of_mem (Set.mem_univ_pi.mpr all)]
    exact (prod_eq_one (fun q _ => Measure.dirac_apply_of_mem (all q))).symm
  · have miss : (fun q => a q (x q)) ∉ Set.univ.pi t := fun h => all (Set.mem_univ_pi.mp h)
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi ht), Set.indicator_of_notMem miss]
    obtain ⟨q,hq⟩ := not_forall.mp all
    symm
    apply prod_eq_zero (mem_univ q)
    rw [Measure.dirac_apply' _ (ht q),Set.indicator_of_notMem hq]

theorem bridge (f : (Q → A) → ℝ) (fm : Measurable f) :
    (∫ x, f x ∂Measure.pi (fun q => weighted (a q) (D.atom q))) =
      D.law.avg (fun x => f (fun q => a q (x q))) := by
  rw [bridge_measure,integral_finsetSum_measure]
  · unfold Law.avg Source.law
    dsimp only
    apply sum_congr rfl
    intro x _
    rw [integral_smul_measure,integral_dirac' _ _ fm.stronglyMeasurable,smul_eq_mul,
      ENNReal.toReal_prod]
    exact congrArg (fun z => z * f (fun q => a q (x q)))
      (prod_congr rfl (fun q _ => ENNReal.toReal_ofReal (D.nonneg q (x q))))
  · intro x _
    exact (integrable_dirac' fm.stronglyMeasurable (by simp)).smul_measure
      (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)

end
end MultiTotal.Moments
