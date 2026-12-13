import TotalColoring.FirstSlots
import TotalColoring.Assembly

/-! Composition of the connected reduction, first extraction, ordinary
slot assignment, and final prescribed-palette theorem. The hypotheses
in AfterFirst are the unfinished construction. -/

namespace TotalColoring

open SimpleGraph Conformability Extraction

/-- Each member of A occurs at its own index, with all induced edges
retained. At these indices the unused colors are provisional. -/
structure AfterFirst {V : Type} (G : SimpleGraph V) (d : ℕ)
    (a : CoreAllowances) (r L : ℝ) (J : ℕ) (A : Finset (Finset V)) where
  boundary : PartialTotalColoring G (Fin (d + 2))
  I : Type
  core : (↥A ⊕ I) → AssignedCore boundary
  disjoint : ∀ i j x y, (core i).inclusion x = (core j).inclusion y → i = j
  blank : ∀ e, boundary.edge e = none ↔ ∃ i x, (core i).inclusion.toLineGraphEmbedding x = e
  fits : ∀ i, (core i).shape.fits (core i).H
  first : ∀ S : A, (core (.inl S)).FirstInput S.val r
  later : ∀ i : I, (core (.inr i)).Estimates a L J

namespace AfterFirst

variable {V : Type} {G : SimpleGraph V} {d : ℕ}
    {a : CoreAllowances} {r L : ℝ} {J : ℕ} {A : Finset (Finset V)}
    (B : AfterFirst G d a r L J A)

theorem exact_at (i : ↥A ⊕ B.I) : (B.core i).ExactAt := by
  intro x e inc
  rw [B.blank]
  constructor
  · rintro ⟨j, f, rfl⟩
    obtain ⟨y, _, same⟩ : ∃ y ∈ f.val, (B.core j).inclusion y = (B.core i).inclusion x :=
      Sym2.mem_map.mp inc
    obtain rfl := B.disjoint j i y x same
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨i, f, rfl⟩

include B in
theorem finish [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (pos : 0 < r) (scale : 160 * r ≤ a.μ)
    (family : FirstFamily G d r a.μ A) :
    Nonempty (SlotBoundary G d a L J) := by
  classical
  have assign (i : ↥A ⊕ B.I) :
      ∃ (unused : Fin (B.core i).n → Fin (d + 2))
        (available : ∀ x, B.boundary.Free ((B.core i).inclusion x) (unused x)),
      ({ B.core i with unused, available } : AssignedCore B.boundary).Estimates a L J := by
    cases i with
    | inl S =>
      exact (B.core (.inl S)).first_slots reg (B.exact_at _) a L J pos scale
        (family.core _ S.property) (B.first S)
    | inr i => exact ⟨_, (B.core (.inr i)).available, B.later i⟩
  choose u free good using assign
  exact ⟨⟨B.boundary, ↥A ⊕ B.I, fun i => { B.core i with unused := u i, available := free i },
    B.disjoint, B.blank, B.fits, good⟩⟩

end AfterFirst

/-- Outstanding uniform construction for the remaining extraction, the
partial coloring, all vertex assignments and the other retained graphs. -/
def RemainingConstruction : Prop :=
  ∃ (a : CoreAllowances) (r L : ℝ) (J D : ℕ), 0 < r ∧ 160 * r ≤ a.μ ∧
    ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      D ≤ d → 2 * d + 1 < Fintype.card V → G.Connected → G.IsRegularOfDegree d →
      ∀ A, FirstFamily G d r a.μ A → Nonempty (AfterFirst G d a r L J A)

theorem boundary_of_remaining (rest : RemainingConstruction) : BoundaryConstruction := by
  obtain ⟨a, r, L, J, D, pos, scale, build⟩ := rest
  refine ⟨a, L, J, max D 1, ?_⟩
  intro d V _ G _ large sparse conn reg
  obtain ⟨threshold, hd⟩ := max_le_iff.mp large
  obtain ⟨A, family⟩ := first_family G reg hd pos scale (by linarith only [a.small])
  obtain ⟨B⟩ := build d V G threshold sparse conn reg A family
  obtain ⟨slots⟩ := B.finish reg pos scale family
  exact ⟨slots.toBoundaryData reg⟩

theorem bound_of_remaining (rest : RemainingConstruction) : LargeDegreeBound :=
  bound_of_boundary_construction (boundary_of_remaining rest)

end TotalColoring
