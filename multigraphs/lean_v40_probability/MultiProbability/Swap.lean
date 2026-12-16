import MultiTotal.Covariance
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
## Exchange of two runs with arbitrary coordinate laws

Record for each coordinate whether either run opens it. On each fiber
of this finite record, the exchange swaps a fixed list of coordinates.
Every fixed exchange preserves both the product law and the record, so
the preimages from the different fibers can be added separately.
-/

namespace MultiTotal.Covariance

open TotalColoring.Selection MeasureTheory
open scoped Classical
noncomputable section

private theorem preserve_fibers {X I : Type} [MeasurableSpace X] [Countable I]
    (μ : Measure X) (p : X → I) (f : I → X → X)
    (mp : ∀ i, MeasurableSet {x | p x = i})
    (hf : ∀ i, MeasurePreserving (f i) μ μ) (stable : ∀ i x, p (f i x) = p x) :
    MeasurePreserving (fun x => f (p x) x) μ μ := by
  let L (i : I) := {x | p x = i}
  have cut (B : Set X) :
      (fun x => f (p x) x) ⁻¹' B = ⋃ i, f i ⁻¹' (L i ∩ B) := by
    ext x
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨p x,stable (p x) x,h⟩
    · intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      have eq : p x = i := (stable i x).symm.trans hi.1
      change f (p x) x ∈ B
      rw [eq]
      exact hi.2
  have measurable (B : Set X) (hB : MeasurableSet B) (i : I) :
      MeasurableSet (f i ⁻¹' (L i ∩ B)) := (hf i).measurable ((mp i).inter hB)
  have mf : Measurable (fun x => f (p x) x) := by
    intro B hB
    rw [cut]
    exact MeasurableSet.iUnion (measurable B hB)
  refine ⟨mf,?_⟩
  apply Measure.ext
  intro B hB
  have dis : Pairwise fun i j => Disjoint (L i ∩ B) (L j ∩ B) := by
    intro i j ne
    refine Set.disjoint_left.mpr fun x hi hj => ne ?_
    exact (show p x = i from hi.1).symm.trans hj.1
  have pre : Pairwise fun i j => Disjoint (f i ⁻¹' (L i ∩ B)) (f j ⁻¹' (L j ∩ B)) := by
    intro i j ne
    refine Set.disjoint_left.mpr fun x hi hj => ne ?_
    have a : p x = i := (stable i x).symm.trans hi.1
    have b : p x = j := (stable j x).symm.trans hj.1
    exact a.symm.trans b
  have union : (⋃ i, L i ∩ B) = B := by
    ext x
    exact ⟨fun h => by obtain ⟨_,_,hx⟩ := Set.mem_iUnion.mp h; exact hx,
      fun hx => Set.mem_iUnion.mpr ⟨p x,rfl,hx⟩⟩
  rw [Measure.map_apply mf hB,cut]
  calc
    _ = ∑' i, μ (f i ⁻¹' (L i ∩ B)) := measure_iUnion pre (measurable B hB)
    _ = ∑' i, μ (L i ∩ B) := tsum_congr fun i =>
      (hf i).measure_preimage ((mp i).inter hB).nullMeasurableSet
    _ = μ (⋃ i, L i ∩ B) := (measure_iUnion dis (fun i => (mp i).inter hB)).symm
    _ = μ B := by rw [union]

variable {Q A : Type}

private def fixedSwap (keep : Q → Prop) (z : Copies Q A) : Copies Q A :=
  (fun q => if keep q then z.1 q else z.2 q,
   fun q => if keep q then z.2 q else z.1 q)

private theorem fixed_either (S : Schedule Q A) (keep : Q → Prop) (z : Copies Q A) :
    S.either (fixedSwap keep z) = S.either z := by
  funext q
  by_cases h : keep q <;> simp [Schedule.either,fixedSwap,h,or_comm]

variable [Fintype Q] [MeasurableSpace A]

private theorem either_fiber (S : Schedule Q A) (op : ∀ q, MeasurableSet {a | S.opened q a})
    (P : Q → Prop) : MeasurableSet {z | S.either z = P} := by
  have eq : {z | S.either z = P} = ⋂ q, {z | S.either z q ↔ P q} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,funext_iff,eq_iff_iff]
  rw [eq]
  apply MeasurableSet.iInter
  intro q
  have a : Measurable (fun z : Copies Q A => z.1 q) :=
    (measurable_pi_apply q).comp measurable_fst
  have b : Measurable (fun z : Copies Q A => z.2 q) :=
    (measurable_pi_apply q).comp measurable_snd
  have he : MeasurableSet {z | S.either z q} := (a (op q)).union (b (op q))
  by_cases h : P q
  · simp only [h,iff_true]
    exact he
  · simp only [h,iff_false]
    exact he.compl

variable (D : Q → Measure A) [∀ q, IsProbabilityMeasure (D q)]

theorem fixed_preserving (keep : Q → Prop) :
    MeasurePreserving (fixedSwap keep) ((Measure.pi D).prod (Measure.pi D))
      ((Measure.pi D).prod (Measure.pi D)) := by
  let μ := fun q => (D q).prod (D q)
  let f (q : Q) (w : A × A) := (if keep q then w.1 else w.2, if keep q then w.2 else w.1)
  have step (q : Q) : MeasurePreserving (f q) (μ q) (μ q) := by
    by_cases h : keep q
    · have eq : f q = id := by funext w; simp [f,h]
      rw [eq]
      exact MeasurePreserving.id _
    · have eq : f q = Prod.swap := by funext w; simp [f,h,Prod.swap]
      rw [eq]
      exact Measure.measurePreserving_swap
  have prod := measurePreserving_pi (α := fun _ : Q => A × A) (β := fun _ : Q => A × A)
    μ μ (f := f) step
  have split := measurePreserving_arrowProdEquivProdArrow A A Q D D
  exact split.comp (prod.comp split.symm)

/-- Keep the open ball around U and swap all other coordinates. The two
runs still have their joint product law after this data-dependent swap. -/
theorem exchange_preserving (S : Schedule Q A) (op : ∀ q, MeasurableSet {a | S.opened q a})
    (n : ℕ) (U : Finset Q) :
    MeasurePreserving (S.exchange n U) ((Measure.pi D).prod (Measure.pi D))
      ((Measure.pi D).prod (Measure.pi D)) :=
  preserve_fibers _ S.either (fun P => fixedSwap (S.near P n U)) (either_fiber S op)
    (fun P => fixed_preserving D (S.near P n U)) (fun P => fixed_either S (S.near P n U))

end
end MultiTotal.Covariance
