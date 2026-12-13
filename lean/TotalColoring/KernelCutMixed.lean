import TotalColoring.Prepared
import TotalColoring.ExtractionCuts

/-! Section 7. A set of original vertices containing both sides of each
paired core that it meets is a union of enlarged cores and exterior
vertices, provided that it misses the ordinary parts. The mixed density
bound then gives a lower bound for its cut in the regular graph. -/

namespace TotalColoring.Prepared

open Finset Extraction Host
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {μ w L r ε : ℝ} {σ α : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}
    (data : Prepared G d μ w L r ε σ α K J A P parts)

theorem paired_union (i) (paired : data.f.family.opposite i ≠ i) :
    ∃ W ∈ P, data.f.family.part i ∪ data.f.family.part (data.f.family.opposite i) =
      enlarged G d μ A P parts W := by
  rcases i with ⟨S | W, ⟨p, hp⟩⟩
  · rcases hp with rfl | rfl <;> exact (paired rfl).elim
  refine ⟨W.val, W.property, ?_⟩
  change p = data.q W ∨ p = (data.q W).swap at hp
  change p.1 ∪ p.2 = _
  rcases hp with rfl | rfl
  · exact (data.good W).union
  · exact (union_comm _ _).trans (data.good W).union

theorem mixed_union (U : Finset V)
    (support : ∀ x ∈ U, data.f.family.exterior x ∨
      ∃ i, data.f.family.opposite i ≠ i ∧ x ∈ data.f.family.part i)
    (whole : ∀ i, data.f.family.opposite i ≠ i → ∀ x ∈ data.f.family.part i, x ∈ U →
      data.f.family.part i ⊆ U ∧ data.f.family.part (data.f.family.opposite i) ⊆ U) :
    ∃ Q ⊆ P, U = U.filter data.f.family.exterior ∪ Q.biUnion (enlarged G d μ A P parts) := by
  let Q := P.filter fun W => enlarged G d μ A P parts W ⊆ U
  refine ⟨Q, filter_subset _ _, ?_⟩
  ext x
  constructor
  · intro hx
    rcases support x hx with away | ⟨i, paired, hit⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, away⟩)
    obtain ⟨W, hw, eq⟩ := data.paired_union i paired
    obtain ⟨left, right⟩ := whole i paired x hit hx
    have chosen : W ∈ Q := mem_filter.mpr ⟨hw, eq ▸ union_subset left right⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨W, chosen, eq ▸ mem_union_left _ hit⟩)
  · intro hx
    rcases mem_union.mp hx with out | inside
    · exact (mem_filter.mp out).1
    obtain ⟨W, hw, hit⟩ := mem_biUnion.mp inside
    exact (mem_filter.mp hw).2 hit

theorem mixed_cut (reg : G.IsRegularOfDegree d) (U : Finset V)
    (support : ∀ x ∈ U, data.f.family.exterior x ∨
      ∃ i, data.f.family.opposite i ≠ i ∧ x ∈ data.f.family.part i)
    (whole : ∀ i, data.f.family.opposite i ≠ i → ∀ x ∈ data.f.family.part i, x ∈ U →
      data.f.family.part i ⊆ U ∧ data.f.family.part (data.f.family.opposite i) ⊆ U)
    (many : ε * d ≤ ((U.filter data.f.family.exterior).card : ℝ))
    (size : (U.card : ℝ) ≤ L * d) :
    r ^ 2 * d * U.card ≤ cut G U := by
  obtain ⟨Q, select, eq⟩ := data.mixed_union U support whole
  have out : U.filter data.f.family.exterior ⊆ exteriorSet G d μ A P parts :=
    fun x hx => (data.exterior x).mp (mem_filter.mp hx).2
  have sparse := data.data.mixedGap Q select _ out many U eq size
  have volume : 2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) + cut G U =
      (U.card : ℝ) * d := by
    rw [← sum_degreeTo_self, cut, cross, ← sum_add_distrib]
    simp_rw [degreeTo_compl, reg _]
    rw [sum_const, nsmul_eq_mul]
  linarith only [sparse, volume]

end TotalColoring.Prepared
