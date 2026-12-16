import MultiTotalNext.First
import MultiTotal.AssemblyCore

/-! Three-step walks in ordinary first cores, including all parallel copies.
Each simple walk can be lifted by choosing one edge name at each step. -/

namespace MultiTotal

open Finset SimpleGraph Overfull TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} {q : ℕ}

namespace Graph

variable [Fintype E] (G : Graph V E)

/-- The retained graph on a first-family vertex set keeps every edge
whose two ends belong to the set. -/
def first_retain (S : Finset V) (P : ↥S → Finset (Fin q)) : RetainedCore G q where
  vertices := S
  edges := G.inside S
  left _ he := (mem_filter.mp he).2.1
  right _ he := (mem_filter.mp he).2.2
  shape := .ordinary
  palette := P

theorem support_walks_le [Fintype V] (L : ℕ) (u v : V) :
    (G.support.finsetWalkLength L u v).card ≤ G.namedWalkCount L u v := by
  unfold namedWalkCount NamedWalk
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _p : ↥(G.support.finsetWalkLength L u v), 1 := by simp
    _ ≤ _ := by
      refine sum_le_sum fun p _ => ?_
      apply Fintype.card_pos_iff.mpr
      refine ⟨fun i => ?_⟩
      have hi : i.val < p.val.length := by
        rw [mem_finsetWalkLength_iff.mp p.property]
        exact i.isLt
      have hit : (G.bundle (p.val.getVert i.val) (p.val.getVert (i.val + 1))).Nonempty :=
        p.val.adj_getVert_succ hi
      exact ⟨hit.choose, hit.choose_spec⟩

/-- Sufficient density for the tight-core walk condition, valid for
either shape. The extra choices at parallel edges can only increase the count. -/
theorem tight_named_walks [Fintype V] (s : CoreShape V) (fits : s.fits G.support)
    (dense : ∀ x, 9 * s.size ≤ 10 * G.support.degree x)
    (u v : V) (pair : s.admissible u v) :
    (1 / 10 : ℝ) * (s.size : ℝ) ^ 2 ≤ G.namedWalkCount 3 u v := by
  have simple := TotalColoring.tight_core_walks G.support s fits dense u v pair
  have lifts : ((G.support.finsetWalkLength 3 u v).card : ℝ) ≤ G.namedWalkCount 3 u v :=
    Nat.cast_le.mpr (G.support_walks_le 3 u v)
  linarith only [simple, lifts, sq_nonneg (s.size : ℝ)]

end Graph

namespace RetainedCore

private theorem bundle_mem [Fintype E] {G : Graph V E} {x y : V} {e : E} :
    e ∈ G.bundle x y ↔ x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by
  rw [Graph.bundle, mem_filter, and_iff_right (mem_univ _)]

variable [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    (C : RetainedCore G q) {d : ℕ} {r α : ℝ}

theorem first_support (induced : C.edges = G.inside C.vertices) (x : ↥C.vertices) :
    degreeTo G.underlying C.vertices x.val ≤ (C.graph.support.degree x : ℝ) := by
  have sub : C.vertices.filter (G.underlying.Adj x.val) ⊆
      (C.graph.support.neighborFinset x).image Subtype.val := by
    intro y hy
    obtain ⟨ys, ne, e, ex, ey⟩ := mem_filter.mp hy
    have xe := x.property
    have he : e ∈ C.edges := by
      rw [induced]
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      grind [Graph.Inc]
    refine mem_image.mpr ⟨⟨y, ys⟩, (C.graph.support.mem_neighborFinset x _).mpr ?_, rfl⟩
    exact ⟨⟨e, he⟩, bundle_mem.mpr ⟨fun h => ne (congrArg Subtype.val h),
      (C.inc_iff _ _).mpr ex, (C.inc_iff _ _).mpr ey⟩⟩
  rw [degreeTo, ← card_neighborFinset_eq_degree]
  exact Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)

/-- The ordinary first cores meet the length-three walk requirement
of Theorem 2.4, for all ordered pairs of ends including identical ends. -/
theorem first_walks (induced : C.edges = G.inside C.vertices)
    (ordinary : C.shape = .ordinary) (core : FirstCore G.underlying d r α C.vertices)
    (width : 100 * r ≤ 1 / 20) (loss : α ≤ 1 / 20) (u v : ↥C.vertices) :
    (1 / 10 : ℝ) * (C.shape.size : ℝ) ^ 2 ≤ C.graph.namedWalkCount 3 u v := by
  rw [ordinary]
  refine C.graph.tight_named_walks .ordinary trivial ?_ u v trivial
  intro x
  rw [CoreShape.size, Fintype.card_coe]
  have low := (core.inside x.val x.property).trans (C.first_support induced x)
  have size := (abs_le.mp core.size).2
  have bound : 9 * (C.vertices.card : ℝ) ≤ 10 * C.graph.support.degree x := by
    linarith only [low, size, mul_le_mul_of_nonneg_right width (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg d), Nat.cast_nonneg (α := ℝ) d]
  exact_mod_cast bound

end RetainedCore

end
end MultiTotal
