import TotalColoring.SlotsMixed

/-! Transport the data of a large piece through a change in the vertex
colours. Every boundary count, hence every signed discrepancy, depends
only on the edge colours. -/

namespace TotalColoring.Piece.Large

open Finset SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {d : ℕ} {a : CoreAllowances}
  {L : ℝ} {J : ℕ} {C : Piece G} {B B' : Paint G d}

def move (h : C.Large B a L J) (same : B'.edge = B.edge) : C.Large B' a L J := by
  have count (S : Finset (Fin C.n)) (c : Fin (d + 2)) :
      C.boundaryCount B' S c = C.boundaryCount B S c := by
    unfold Piece.boundaryCount
    refine congrArg Finset.card (filter_congr ?_)
    intro x _
    unfold Piece.hits
    rw [same]
  cases h with
  | ordinary o =>
    refine .ordinary ⟨o.shape, o.induced, o.t, o.typeBound, o.α, o.small, o.thin,
      o.sparse, o.size, o.order, o.degree, o.walks, ?_⟩
    intro c
    change (C.boundaryCount B' univ c : ℝ) ≤ _
    rw [count]
    exact o.boundary c
  | bipartite b =>
    refine .bipartite ⟨b.X, b.Y, b.shape, b.cross, b.t, b.typeBound, b.α, b.nonneg,
      b.small, b.tiny, b.thin, b.sparse, b.size, b.order, b.degree, b.walks, ?_, ?_, ?_⟩
    · intro c
      rw [count]
      exact b.left c
    · intro c
      rw [count]
      exact b.right c
    · simpa only [Piece.discrepancy, count] using b.total

end TotalColoring.Piece.Large
