import TotalColoring.SlotsMixedBipartite

/-!
# Coloring all large cores together

The family can interleave ordinary and bipartite pieces. At each step
the chosen colors avoid earlier choices in every other piece. The slot
inputs use only the completed vertex coloring and the unchanged edges.
-/

namespace TotalColoring

open Conformability SimpleGraph Finset LargeCore
open scoped Classical

variable {V I : Type} {G : SimpleGraph V} {d : ℕ} {a : CoreAllowances}
  {L : ℝ} {J : ℕ}

namespace Piece

/-- All data for one large piece before any of its vertices are colored. -/
inductive Large (C : Piece G) (B : Paint G d) (a : CoreAllowances) (L : ℝ) (J : ℕ)
  | ordinary (data : C.Ordinary B a L J)
  | bipartite (data : C.Bipartite B a L J)

namespace Large

variable {B : Paint G d} {C : Piece G} (data : C.Large B a L J)

def test (f : Fin C.n → Fin (d + 2)) : Prop :=
  match data with
  | .ordinary o => o.cap f
  | .bipartite b => b.cap f

theorem input [Fintype V] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree d)
    (big : 100 ≤ L + 2) (large : uniformThreshold (L + 2) J ≤ d) (enough : a.Enough L J d)
    {Q : PartialTotalColoring G (Fin (d + 2))} (same : Q.edge = B.edge)
    (low : data.test (fun x => Q.vertex (C.inclusion x)))
    {u : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (u x)) (exactAt : (C.assign ok).ExactAt) :
    (C.assign ok).LargeOrdinaryInput a L J ∨ (C.assign ok).BipartiteInput a L J := by
  cases data with
  | ordinary o => exact .inl (o.input big large same low ok)
  | bipartite b => exact .inr (b.input reg big enough same low ok exactAt)

end Large
end Piece

namespace Paint

variable [Fintype V] [DecidableRel G.Adj] (B : Paint G d) (C : I → Piece G)
    (data : ∀ i, (C i).Large B a L J)

theorem can_assign_large (reg : G.IsRegularOfDegree d) (big : 100 ≤ L + 2)
    (large : uniformThreshold (L + 2) J ≤ d)
    (blank : ∀ i e, B.edge ((C i).inclusion.toLineGraphEmbedding e) = none) (i : I) :
    B.CanAssign C (fun j => (data j).test) i := by
  dsimp only [CanAssign]
  cases data i with
  | ordinary o => exact o.choose reg big large (blank i)
  | bipartite b => exact b.choose reg big large (blank i)

include data in
/-- The hypothesis on uncolored edges is local to the family. Other
retained cores with already assigned vertex colors need not be included. -/
theorem large_mixed [Fintype I] (reg : G.IsRegularOfDegree d)
    (big : 100 ≤ L + 2) (large : uniformThreshold (L + 2) J ≤ d) (enough : a.Enough L J d)
    (blank : ∀ i e, B.edge ((C i).inclusion.toLineGraphEmbedding e) = none)
    (closed : ∀ i x (e : G.edgeSet), (C i).inclusion x ∈ e.val → B.edge e = none →
      ∃ f, (C i).inclusion.toLineGraphEmbedding f = e)
    (separate : ∀ i j x y, (C i).inclusion x = (C j).inclusion y → i = j)
    (remaining : ∀ v, B.vertex v = none ↔ ∃ i x, (C i).inclusion x = v) :
    ∃ Q : PartialTotalColoring G (Fin (d + 2)), Q.edge = B.edge ∧
      (∀ v c, B.vertex v = some c → Q.vertex v = c) ∧
      ∀ {u : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (u x)) i,
        ((C i).assign ok).LargeOrdinaryInput a L J ∨ ((C i).assign ok).BipartiteInput a L J := by
  obtain ⟨Q, eq, old, counts⟩ :=
    B.simultaneous C (fun i => (data i).test) separate remaining
      (B.can_assign_large C data reg big large blank)
  refine ⟨Q, eq, old, fun {_} ok i => (data i).input reg big large enough eq (counts i) ok ?_⟩
  intro x e inc
  rw [eq]
  refine ⟨closed i x e inc, ?_⟩
  rintro ⟨f, rfl⟩
  exact blank i f

end Paint

end TotalColoring
