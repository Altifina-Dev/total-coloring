import TotalColoring.Construction
import TotalColoring.SlotsLarge
import TotalColoring.SlotsBipartiteInput

/-! Composition from the stage before assigning any unused colors.
The remaining input is a partial total coloring with local conditions
on the boundary edges, the chosen vertex colors and the retained graphs. -/

namespace TotalColoring

open SimpleGraph Conformability Extraction Overfull

/-- A retained subgraph with no lists or color assignments. -/
structure Piece {V : Type} (G : SimpleGraph V) where
  n : ℕ
  H : SimpleGraph (Fin n)
  adj : DecidableRel H.Adj
  inclusion : H.Copy G
  shape : CoreShape (Fin n)
  fits : shape.fits H

def Piece.assign {V : Type} {G : SimpleGraph V} {d : ℕ} (C : Piece G)
    {P : PartialTotalColoring G (Fin (d + 2))}
    {u : V → Fin (d + 2)} (ok : ∀ x, P.Free x (u x)) : AssignedCore P :=
  ⟨C.n, C.H, C.adj, C.inclusion, C.shape, fun i => u (C.inclusion i), fun i => ok (C.inclusion i)⟩

/-- The universal quantifier over u just allows the existing count definitions
to be evaluated with arbitrary unused labels. None of the input conditions
tests the labels u. -/
structure VertexStage {V : Type} (G : SimpleGraph V) (d : ℕ)
    (a : CoreAllowances) (r L : ℝ) (J : ℕ) (A : Finset (Finset V)) where
  boundary : PartialTotalColoring G (Fin (d + 2))
  I : Type
  piece : (↥A ⊕ I) → Piece G
  disjoint : ∀ i j x y, (piece i).inclusion x = (piece j).inclusion y → i = j
  blank : ∀ e, boundary.edge e = none ↔ ∃ i x, (piece i).inclusion.toLineGraphEmbedding x = e
  first : ∀ {u : V → Fin (d + 2)} (ok : ∀ x, boundary.Free x (u x)) (S : A),
    ((piece (.inl S)).assign ok).FirstInput S.val r
  later : ∀ {u : V → Fin (d + 2)} (ok : ∀ x, boundary.Free x (u x)) (i : I),
    ((piece (.inr i)).assign ok).LargeOrdinaryInput a L J ∨
    ((piece (.inr i)).assign ok).BipartiteInput a L J

namespace VertexStage

variable {V : Type} {G : SimpleGraph V} {d : ℕ}
    {a : CoreAllowances} {r L : ℝ} {J : ℕ} {A : Finset (Finset V)}
    (B : VertexStage G d a r L J A)

include B

theorem assign_later [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (hd : 0 < d) (enough : a.Enough L J d) :
    Nonempty (AfterFirst G d a r L J A) := by
  classical
  obtain ⟨u, ok⟩ := AssignedCore.provisional_unused B.boundary (fun v => (reg v).le)
  let C := fun i => (B.piece i).assign ok
  have exactAt (i : ↥A ⊕ B.I) : (C i).ExactAt := by
    intro x e inc
    rw [B.blank]
    constructor
    · rintro ⟨j, f, rfl⟩
      obtain ⟨y, _, same⟩ : ∃ y ∈ f.val, (B.piece j).inclusion y = (B.piece i).inclusion x :=
        Sym2.mem_map.mp inc
      obtain rfl := B.disjoint j i y x same
      exact ⟨f, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨i, f, rfl⟩
  have assign (i : ↥A ⊕ B.I) :
      ∃ (unused : Fin (C i).n → Fin (d + 2))
        (available : ∀ x, B.boundary.Free ((C i).inclusion x) (unused x)),
      ∀ j, i = Sum.inr j →
        ({ C i with unused, available } : AssignedCore B.boundary).Estimates a L J := by
    cases i with
    | inl S => exact ⟨_, (C (.inl S)).available, fun _ h => nomatch h⟩
    | inr i =>
      suffices ∃ (unused : Fin (C (.inr i)).n → Fin (d + 2))
          (available : ∀ x, B.boundary.Free ((C (.inr i)).inclusion x) (unused x)),
          ({ C (.inr i) with unused, available } : AssignedCore B.boundary).Estimates a L J by
        obtain ⟨v, free, est⟩ := this
        exact ⟨v, free, fun _ _ => est⟩
      rcases B.later ok i with ordinary | bip
      · exact (C (.inr i)).large_ordinary_slots reg (exactAt _) enough ordinary
      · exact (C (.inr i)).bipartite_slots reg (exactAt _) (B.piece (.inr i)).fits hd bip
  choose v free est using assign
  refine ⟨⟨B.boundary, B.I, fun i => { C i with unused := v i, available := free i },
    B.disjoint, B.blank, fun i => (B.piece i).fits, ?_, fun i => est (.inr i) i rfl⟩⟩
  intro S
  exact B.first ok S

end VertexStage

/-- Uniform input still needed from Sections 3–11. This excludes the
initial extraction, all unused-label choices and final list realization. -/
def VertexConstruction : Prop :=
  ∃ (a : CoreAllowances) (r L : ℝ) (J D : ℕ), 0 < r ∧ 160 * r ≤ a.μ ∧
    ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      D ≤ d → 2 * d + 1 < Fintype.card V → G.Connected → G.IsRegularOfDegree d →
      ∀ A, FirstFamily G d r a.μ A → Nonempty (VertexStage G d a r L J A)

theorem remaining_of_vertices (build : VertexConstruction) : RemainingConstruction := by
  obtain ⟨a, r, L, J, D, pos, scale, make⟩ := build
  obtain ⟨K, enough⟩ := a.exists_threshold L J
  refine ⟨a, r, L, J, max (max D 1) K, pos, scale, ?_⟩
  intro d V _ G _ large sparse conn reg A family
  obtain ⟨first, last⟩ := max_le_iff.mp large
  obtain ⟨threshold, hd⟩ := max_le_iff.mp first
  obtain ⟨B⟩ := make d V G threshold sparse conn reg A family
  exact B.assign_later reg hd (enough d last)

theorem bound_of_vertices (build : VertexConstruction) : LargeDegreeBound :=
  bound_of_remaining (remaining_of_vertices build)

end TotalColoring
