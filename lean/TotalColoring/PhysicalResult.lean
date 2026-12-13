import TotalColoring.PhysicalPaint
import TotalColoring.PhysicalPull
import TotalColoring.PhysicalCounts
import TotalColoring.SlotsTightPaint
import TotalColoring.Contacts

/-! Return from the physical subgraph on the host vertex set to
the original graph. All color names use the same bijection, so
the boundary counts and the signed discrepancies are unchanged. -/

namespace TotalColoring.Oriented.System

open Finset Extraction SimpleGraph
open scoped Classical
noncomputable section

variable {Z V C : Type} {G L : SimpleGraph Z} {K : SimpleGraph V} {d : ℕ}

structure Rendering (G L : SimpleGraph Z) (j : Z ↪ V)
    (M : Classes K C) (X : Finset Z) (f : ↥X → C) (r : C ≃ Fin (d + 2)) where
  paint : Paint G d
  vertex : ∀ x c, paint.vertex x = some (r c) ↔ ∃ hx : x ∈ X, f ⟨x,hx⟩ = c
  remaining : ∀ x, paint.vertex x = none ↔ x ∉ X
  blank : ∀ (e : G.edgeSet) x y, e.val = s(x,y) → (paint.edge e = none ↔ ¬L.Adj x y)
  edge : ∀ (e : G.edgeSet) x y, e.val = s(x,y) →
    ∀ c, paint.edge e = some (r c) ↔ M.edge c (j x) (j y)
  contact : ∀ v c, paint.adjacentColor v (r c) ↔ ∃ x : X, f x = c ∧ G.Adj v x.val
  count : ∀ (P : Piece G) S c, (P.boundaryCount paint S (r c) : ℝ) =
    M.count c ((S.map P.inclusion.toEmbedding).map j)
  discrepancy : ∀ (P : Piece G) S T c, (P.discrepancy paint S T (r c) : ℝ) =
    M.discrepancy ((S.map P.inclusion.toEmbedding).map j) ((T.map P.inclusion.toEmbedding).map j) c

theorem Classes.render (M : Classes K C) (j : Z ↪ V)
    (same : ∀ x y, K.Adj (j x) (j y) ↔ L.Adj x y)
    (inside : ∀ x y, K.Adj (j x) y → ∃ z, j z = y)
    (sub : L ≤ G) (full : M.covers)
    (X : Finset Z) (f : ↥X → C)
    (proper : ∀ x y, G.Adj x.val y.val → f x ≠ f y)
    (valid : ∀ x, M.free (f x) (j x.val))
    (r : C ≃ Fin (d + 2)) : Nonempty (Rendering G L j M X f r) := by
  let N := M.pull j L same
  obtain ⟨B, vertex, blank, edge⟩ := N.to_paint sub (M.pull_cover j L same full) X f proper
    (fun x => (M.pull_free j L same inside _ _).mpr (valid x)) r
  refine ⟨⟨B, vertex, ?_, blank, edge, ?_, ?_, ?_⟩⟩
  · intro x
    constructor
    · intro h hx
      have := (vertex x _).mpr ⟨hx, rfl⟩
      rw [h] at this
      contradiction
    · intro no
      cases eq : B.vertex x with
      | none => rfl
      | some a =>
        obtain ⟨c, rfl⟩ := r.surjective a
        exact (no ((vertex x c).mp eq).choose).elim
  · intro v c
    constructor
    · rintro ⟨x, adj, hx⟩
      obtain ⟨inX, eq⟩ := (vertex x c).mp hx
      exact ⟨⟨x,inX⟩, eq, adj⟩
    · rintro ⟨x, eq, adj⟩
      exact ⟨x.val, adj, (vertex x.val c).mpr ⟨x.property, eq⟩⟩
  · intro P S c
    exact (N.physical_count r sub B edge P S c).trans (M.pull_count j L same inside c _)
  · intro P S T c
    exact (N.physical_discrepancy r sub B edge P S T c).trans
      (M.pull_discrepancy j L same inside _ _ c)

end
end TotalColoring.Oriented.System
