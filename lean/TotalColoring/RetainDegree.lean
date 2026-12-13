import TotalColoring.RetainImage
import TotalColoring.Extraction

/-! The degree of a vertex in a retained piece is its number of host
neighbors in the opposite side. This applies also to equal sides. -/

namespace TotalColoring.Retained

open SimpleGraph Finset Extraction
open scoped Classical

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} (R : Retained G S T)

private theorem degree_eq (x : Fin R.C.n) (Y : Finset (Fin R.C.n)) (A : Finset V)
    (im : Y.map R.C.inclusion.toEmbedding = A)
    (rel : ∀ y, R.C.H.Adj x y ↔ y ∈ Y ∧ G.Adj (R.C.inclusion x) (R.C.inclusion y)) :
    let _ := R.C.adj
    (R.C.H.degree x : ℝ) = degreeTo G A (R.C.inclusion x) := by
  let _ := R.C.adj
  have eq : (R.C.H.neighborFinset x).map R.C.inclusion.toEmbedding =
      A.filter (G.Adj (R.C.inclusion x)) := by
    ext v
    rw [mem_map, mem_filter, ← im, mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy', h⟩ := (rel y).mp ((R.C.H.mem_neighborFinset x y).mp hy)
      exact ⟨⟨y, hy', rfl⟩, h⟩
    · rintro ⟨⟨y, hy, rfl⟩, h⟩
      exact ⟨y, (R.C.H.mem_neighborFinset x y).mpr ((rel y).mpr ⟨hy, h⟩), rfl⟩
  rw [degreeTo, ← eq, card_map, card_neighborFinset_eq_degree]

theorem left_degree (x : Fin R.C.n) (hx : x ∈ R.X) :
    let _ := R.C.adj
    (R.C.H.degree x : ℝ) = degreeTo G T (R.C.inclusion x) := by
  refine R.degree_eq x R.Y T R.right (fun y => ⟨?_, fun h => R.cross x hx y h.1 h.2⟩)
  intro h
  obtain ⟨a, h'⟩ := (R.adj x y).mp h
  refine ⟨?_, a⟩
  rcases h' with h' | h'
  · exact h'.2
  by_cases eq : S = T
  · rw [R.right_univ eq]
    exact mem_univ _
  · exact False.elim (disjoint_left.mp (R.apart eq) hx h'.1)

theorem right_degree (x : Fin R.C.n) (hx : x ∈ R.Y) :
    let _ := R.C.adj
    (R.C.H.degree x : ℝ) = degreeTo G S (R.C.inclusion x) := by
  refine R.degree_eq x R.X S R.left
    (fun y => ⟨?_, fun h => (R.cross y h.1 x hx h.2.symm).symm⟩)
  intro h
  obtain ⟨a, h'⟩ := (R.adj x y).mp h
  refine ⟨?_, a⟩
  rcases h' with h' | h'
  · by_cases eq : S = T
    · rw [R.left_univ eq]
      exact mem_univ _
    · exact False.elim (disjoint_left.mp (R.apart eq) h'.1 hx)
  · exact h'.2

theorem degree {b : ℝ} (left : ∀ v ∈ S, b ≤ degreeTo G T v)
    (right : ∀ v ∈ T, b ≤ degreeTo G S v) :
    let _ := R.C.adj
    ∀ x, b ≤ (R.C.H.degree x : ℝ) := by
  intro _ x
  rcases mem_union.mp (R.inside x) with h | h
  · exact (left _ h).trans_eq (R.left_degree x ((R.mem_left x).mp h)).symm
  · exact (right _ h).trans_eq (R.right_degree x ((R.mem_right x).mp h)).symm

end TotalColoring.Retained
