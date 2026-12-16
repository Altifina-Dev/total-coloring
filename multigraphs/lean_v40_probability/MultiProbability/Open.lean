import MultiProbability.OpenPair
import MultiTotal.Covariance
import Mathlib.MeasureTheory.Integral.Prod

/-! The simultaneous open-event bound in Lemma 2.9. Only the coordinate
index set is finite. A coordinate may have an arbitrary probability law. -/

namespace MultiTotal.Covariance
open TotalColoring.Selection MeasureTheory
noncomputable section

variable {Q A : Type} [Fintype Q] [MeasurableSpace A]
    (D : Q → Measure A) [∀ q, IsProbabilityMeasure (D q)] (S : Schedule Q A)

theorem open_bound (op : ∀ q, MeasurableSet {a | S.opened q a}) (p : Q → ℝ)
    (hp : ∀ q, (D q).real {a | S.opened q a} ≤ p q) (T : Finset Q) :
    ((Measure.pi D).prod (Measure.pi D)).real {z | ∀ q ∈ T, S.either z q} ≤
      ∏ q ∈ T, 2 * p q := by
  let O (q : Q) : Set A := {a | S.opened q a}
  let U (q : Q) : Set (A × A) := (O q ×ˢ Set.univ) ∪ (Set.univ ×ˢ O q)
  have measurable (q : Q) : MeasurableSet (U q) :=
    ((op q).prod MeasurableSet.univ).union (MeasurableSet.univ.prod (op q))
  have raw (q : Q) : ((D q).prod (D q)).real (U q) ≤ 2 * p q := by
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one, one_mul, two_mul]
    exact add_le_add (hp q) (hp q)
  have eq : { z | ∀ q ∈ T, S.either z q } =
      (fun z : (Q → A) × (Q → A) => fun q => (z.1 q, z.2 q)) ⁻¹' (T : Set Q).pi U := by
    ext z
    simp [Set.mem_pi, U, O, Schedule.either]
  have ok : MeasurableSet ((T : Set Q).pi U) :=
    MeasurableSet.pi T.finite_toSet.countable (fun q _ => measurable q)
  rw [eq, (pair_measure D).measureReal_preimage ok.nullMeasurableSet]
  have formula : (Measure.pi (fun q => (D q).prod (D q))).real ((T : Set Q).pi U) =
      ∏ q ∈ T, ((D q).prod (D q)).real (U q) := by
    simp only [measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  rw [formula]
  exact Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) (fun q _ => raw q)

end
end MultiTotal.Covariance
