import TotalColoring.CoresBounds

/-!
# From assigned slots to prescribed palettes

The lists in Sections 10 and 11 of v66 are determined by the boundary,
vertex and unused colors. For each color, vertices of a part fall into
four disjoint classes according as the color occurs on a boundary edge,
is the vertex color, is unused, or is in the list. This partition converts
the ordinary parity rule and the signed bipartite correction into the
support conditions of the prescribed-palette theorem.
-/

namespace TotalColoring

open SimpleGraph Overfull Conformability Finset
open scoped Classical

/-- The vertex colors are already part of the partial coloring. An unused
color at a core vertex must avoid both its vertex color and all colored edges. -/
structure AssignedCore {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (P : PartialTotalColoring G (Fin (d + 2))) where
  n : ℕ
  H : SimpleGraph (Fin n)
  adj : DecidableRel H.Adj
  inclusion : H.Copy G
  shape : CoreShape (Fin n)
  unused : Fin n → Fin (d + 2)
  available : ∀ x, P.Free (inclusion x) (unused x)

namespace AssignedCore

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
  {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)

def hit (x : Fin C.n) (c : Fin (d + 2)) : Prop :=
  ∃ e : G.edgeSet, C.inclusion x ∈ e.val ∧ P.edge e = some c

noncomputable def boundaryColors (x : Fin C.n) : Finset (Fin (d + 2)) :=
  univ.filter (C.hit x)

noncomputable def lists (x : Fin C.n) : Finset (Fin (d + 2)) :=
  ((C.boundaryColors x)ᶜ.erase (P.vertex (C.inclusion x))).erase (C.unused x)

noncomputable def retained : RetainedCore G (d + 2) :=
  ⟨C.n, C.H, C.adj, C.inclusion, C.shape, C.lists⟩

theorem mem_lists (x : Fin C.n) (c : Fin (d + 2)) :
    c ∈ C.lists x ↔ ¬C.hit x c ∧ P.vertex (C.inclusion x) ≠ c ∧ C.unused x ≠ c := by
  simp only [lists, boundaryColors, mem_erase, mem_compl, mem_filter, mem_univ, true_and]
  grind

theorem free (x : Fin C.n) (c : Fin (d + 2)) (h : c ∈ C.lists x) :
    P.Free (C.inclusion x) c := by
  obtain ⟨no, vertex, _⟩ := (C.mem_lists x c).mp h
  exact ⟨vertex, fun e he eq => no ⟨e, he, eq⟩⟩

theorem vertex_missed (x : Fin C.n) : ¬C.hit x (P.vertex (C.inclusion x)) := by
  rintro ⟨e, hv, he⟩
  exact P.compatible e _ _ hv he rfl

theorem unused_missed (x : Fin C.n) : ¬C.hit x (C.unused x) := by
  rintro ⟨e, hv, he⟩
  exact (C.available x).2 e hv he

/-- The two colors deleted at the vertex are distinct and available. -/
theorem row_identity (x : Fin C.n) :
    (C.lists x).card + (C.boundaryColors x).card = d := by
  have v : P.vertex (C.inclusion x) ∈ (C.boundaryColors x)ᶜ := by
    simpa [boundaryColors] using C.vertex_missed x
  have u : C.unused x ∈ (C.boundaryColors x)ᶜ.erase (P.vertex (C.inclusion x)) := by
    refine mem_erase.mpr ⟨(C.available x).1.symm, ?_⟩
    simpa [boundaryColors] using C.unused_missed x
  have first := card_erase_add_one v
  have second := card_erase_add_one u
  have all := card_add_card_compl (C.boundaryColors x)
  rw [Fintype.card_fin] at all
  unfold lists
  omega

noncomputable def boundaryCount (S : Finset (Fin C.n)) (c : Fin (d + 2)) : ℕ :=
  (S.filter fun x => C.hit x c).card

def vertices (S : Finset (Fin C.n)) (c : Fin (d + 2)) : ℕ :=
  (S.filter fun x => P.vertex (C.inclusion x) = c).card

def reserves (S : Finset (Fin C.n)) (c : Fin (d + 2)) : ℕ :=
  (S.filter fun x => C.unused x = c).card

/-- Exact support identity for any subset of the core. -/
theorem support_identity (S : Finset (Fin C.n)) (c : Fin (d + 2)) :
    CoreShape.requests C.lists S c + C.boundaryCount S c +
      C.vertices S c + C.reserves S c = S.card := by
  unfold CoreShape.requests boundaryCount vertices reserves
  simp only [card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ S, (1 : ℕ) := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hv : P.vertex (C.inclusion x) = c
      · subst c
        simp [mem_lists, C.vertex_missed x, (C.available x).1.symm]
      by_cases hu : C.unused x = c
      · subst c
        simp [mem_lists, C.unused_missed x, hv]
      by_cases hit : C.hit x c <;> simp [mem_lists, hit, hv, hu]
    _ = _ := by simp

/-- Ordinary rule. One unused slot for each odd support after vertex
coloring, followed by any number of equal-color pairs. -/
def OrdinaryRule : Prop :=
  ∀ c, ∃ pairs : ℕ, C.reserves univ c =
    (C.n - C.boundaryCount univ c - C.vertices univ c) % 2 + 2 * pairs

noncomputable def discrepancy (A B : Finset (Fin C.n)) (c : Fin (d + 2)) : ℤ :=
  (C.boundaryCount A c : ℤ) - C.boundaryCount B c - ((A.card : ℤ) - B.card)

/-- The initial slots correct the discrepancy. All other slots occur in
equal numbers on the two parts, whether they are vertex or unused slots. -/
def BipartiteRule (A B : Finset (Fin C.n)) : Prop :=
  ∀ c, ∃ extra : ℕ,
    C.vertices A c + C.reserves A c = (-C.discrepancy A B c).toNat + extra ∧
    C.vertices B c + C.reserves B c = (C.discrepancy A B c).toNat + extra

theorem even_supports (rule : C.OrdinaryRule) (c : Fin (d + 2)) :
    Even (CoreShape.requests C.lists univ c) := by
  obtain ⟨pairs, count⟩ := rule c
  have eq := C.support_identity univ c
  rw [card_univ, Fintype.card_fin] at eq
  rw [Nat.even_iff]
  omega

theorem equal_supports (A B : Finset (Fin C.n)) (rule : C.BipartiteRule A B)
    (c : Fin (d + 2)) :
    CoreShape.requests C.lists A c = CoreShape.requests C.lists B c := by
  obtain ⟨extra, left, right⟩ := rule c
  unfold discrepancy at left right
  have := C.support_identity A c
  have := C.support_identity B c
  omega

/-- Separate caps for the boundary, vertex and unused counts. -/
def Caps (S : Finset (Fin C.n)) (budget : ℝ) : Prop :=
  ∃ b v u : ℝ, b + v + u ≤ budget ∧
    ∀ c, (C.boundaryCount S c : ℝ) ≤ b ∧ (C.vertices S c : ℝ) ≤ v ∧
      (C.reserves S c : ℝ) ≤ u

theorem missing_le {S : Finset (Fin C.n)} {budget : ℝ} (caps : C.Caps S budget)
    (c : Fin (d + 2)) :
    (S.card - CoreShape.requests C.lists S c : ℕ) ≤ budget := by
  obtain ⟨b, v, u, sum, each⟩ := caps
  have h := C.support_identity S c
  rw [show S.card - CoreShape.requests C.lists S c =
    C.boundaryCount S c + C.vertices S c + C.reserves S c by omega]
  push_cast
  exact (add_le_add (add_le_add (each c).1 (each c).2.1) (each c).2.2).trans sum

def SlotCounts (ordinary bipartite : ℝ) : Prop :=
  match C.shape with
  | .ordinary => C.OrdinaryRule ∧ C.Caps univ ordinary
  | .bipartite A B => C.BipartiteRule A B ∧ C.Caps A bipartite ∧ C.Caps B bipartite

theorem core_supports {ordinary bipartite : ℝ} (counts : C.SlotCounts ordinary bipartite) :
    CoreSupports C.shape C.lists ordinary bipartite := by
  unfold SlotCounts at counts
  cases h : C.shape with
  | ordinary =>
    rw [h] at counts
    intro c
    have cap := C.missing_le counts.2 c
    rw [card_univ, Fintype.card_fin] at cap
    exact ⟨C.even_supports counts.1 c, cap⟩
  | bipartite A B =>
    rw [h] at counts
    exact fun c => ⟨C.equal_supports A B counts.1 c,
      C.missing_le counts.2.1 c, C.missing_le counts.2.2 c⟩

end AssignedCore
end TotalColoring
