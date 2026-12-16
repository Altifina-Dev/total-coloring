import Mathlib.MeasureTheory.Constructions.Pi

/-! Pairing the coordinates of two independent runs. Mathlib proves the
opposite direction by testing products of measurable rectangles. -/

namespace MultiTotal.Covariance
open MeasureTheory
noncomputable section

variable {Q A : Type} [Fintype Q] [MeasurableSpace A]
    (D : Q → Measure A) [∀ q, IsProbabilityMeasure (D q)]

theorem pair_measure :
    MeasurePreserving (fun z : (Q → A) × (Q → A) => fun q => (z.1 q, z.2 q))
      ((Measure.pi D).prod (Measure.pi D)) (Measure.pi (fun q => (D q).prod (D q))) :=
  MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow A A Q)
    (measurePreserving_arrowProdEquivProdArrow A A Q D D)

end
end MultiTotal.Covariance
