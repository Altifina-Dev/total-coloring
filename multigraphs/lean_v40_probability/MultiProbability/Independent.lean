import MultiProbability.Product
import Mathlib.Probability.Independence.Basic

/-! Independent random variables have the product of their marginal
laws. Pull the estimate back to the original sample space. -/

namespace MultiTotal.Covariance

open Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

variable {Q A H Ω : Type} [Fintype Q] [DecidableEq Q] [MeasurableSpace A] [MeasurableSpace Ω]

theorem path_covariance_independent (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Q → Ω → A) (xm : ∀ q, Measurable (X q)) (ind : iIndepFun X μ)
    (adj : Q → Finset Q) (opened : Q → A → Prop) (p : Q → ℝ)
    (n : ℕ) (h : (Q → A) → Q → H) (U V : Finset Q) (f g : (Q → A) → ℝ)
    (symm : ∀ i j, j ∈ adj i → i ∈ adj j)
    (op : ∀ q, MeasurableSet {a | opened q a})
    (hp : ∀ q, μ.real {ω | opened q (X q ω)} ≤ p q)
    (inf : Influence adj opened n h)
    (fm : Measurable f) (gm : Measurable g)
    (fr : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (gr : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf : Observes h U f) (hg : Observes h V g) :
    |(∫ ω, f (fun q => X q ω) * g (fun q => X q ω) ∂μ) -
      (∫ ω, f (fun q => X q ω) ∂μ) * (∫ ω, g (fun q => X q ω) ∂μ)| ≤
        pathSum adj U V (2*n) p := by
  let D (q) := μ.map (X q)
  have pd (q) : IsProbabilityMeasure (D q) :=
    (Measure.isProbabilityMeasure_map_iff (xm q).aemeasurable).mpr inferInstance
  have bound (q) : (D q).real {a | opened q a} ≤ p q := by
    unfold D
    rw [Measure.real,Measure.map_apply (xm q) (op q)]
    exact hp q
  have joint : Measurable (fun ω q => X q ω) := Measurable.of_eval xm
  have eq : μ.map (fun ω q => X q ω) = Measure.pi D :=
    ind.map_fun_eq_pi_map (fun q => (xm q).aemeasurable)
  have b := path_covariance_product D adj opened p n h U V f g symm op bound inf fm gm fr gr hf hg
  rw [← eq,integral_map joint.aemeasurable
    (show Measurable (fun x => f x * g x) from fm.mul gm).aestronglyMeasurable,
    integral_map joint.aemeasurable fm.aestronglyMeasurable,
    integral_map joint.aemeasurable gm.aestronglyMeasurable] at b
  exact b

end
end MultiTotal.Covariance
