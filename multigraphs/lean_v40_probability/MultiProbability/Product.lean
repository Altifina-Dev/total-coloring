import MultiProbability.Integral
import MultiProbability.Open
import MultiProbability.Swap
import MultiProbability.WalkEvents

/-! The covariance inequality on an arbitrary product of probability
spaces with a common value type. The coefficient is one. -/

namespace MultiTotal.Covariance

open Finset MeasureTheory TotalColoring.Selection
open private environment from MultiTotal.Covariance
open scoped Classical
noncomputable section

variable {Q A H : Type} [Fintype Q] [DecidableEq Q] [MeasurableSpace A]

theorem path_covariance_product (D : Q → Measure A) [∀ q, IsProbabilityMeasure (D q)]
    (adj : Q → Finset Q) (opened : Q → A → Prop) (p : Q → ℝ)
    (n : ℕ) (h : (Q → A) → Q → H) (U V : Finset Q) (f g : (Q → A) → ℝ)
    (symm : ∀ i j, j ∈ adj i → i ∈ adj j)
    (op : ∀ q, MeasurableSet {a | opened q a})
    (hp : ∀ q, (D q).real {a | opened q a} ≤ p q)
    (inf : Influence adj opened n h)
    (fm : Measurable f) (gm : Measurable g)
    (fr : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (gr : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf : Observes h U f) (hg : Observes h V g) :
    |(∫ x, f x * g x ∂Measure.pi D) -
      (∫ x, f x ∂Measure.pi D) * (∫ x, g x ∂Measure.pi D)| ≤
        pathSum adj U V (2*n) p := by
  let S := environment adj symm opened
  have pres := exchange_preserving D S op n U
  have le := covariance_coupling (Measure.pi D) (S.exchange n U) pres f g fm gm fr gr
    (connection S U V (2*n)) (measurable_connection S op U V (2*n))
    (fun z hz => exchange_value S inf hf hg z (mt (connection_of_joined S) hz))
  exact le.trans (connection_le S _ p (open_bound D S op p hp) U V (2*n))

end
end MultiTotal.Covariance
