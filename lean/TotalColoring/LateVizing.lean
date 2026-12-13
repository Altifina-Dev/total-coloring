import TotalColoring.LateDegree
import LeanPool.Vizing.Main

/-! Section 9. Properly color the remaining edges with the late
palette. At a waiting vertex exactly two colors are free, a count
valid for any family of matchings that covers all remaining edges. -/

namespace TotalColoring.Oriented.System

open Finset SimpleGraph
open scoped Classical

variable {V C : Type} {G : SimpleGraph V} {p : ℕ}

def Classes.ofLineColoring (f : G.lineGraph.Coloring C) : Classes G C where
  edge c x y := ∃ h : G.Adj x y, f ⟨s(x, y), h⟩ = c
  sub := by
    rintro _ _ _ ⟨h, _⟩
    exact h
  symm := by
    rintro c x y ⟨h, eq⟩
    have swap : (⟨s(y, x), h.symm⟩ : G.edgeSet) = ⟨s(x, y), h⟩ := Subtype.ext Sym2.eq_swap
    exact ⟨h.symm, (congrArg f swap).trans eq⟩
  unique := by
    rintro c x y z ⟨h, hy⟩ ⟨k, hz⟩
    by_contra ne
    have distinct : (⟨s(x, y), h⟩ : G.edgeSet) ≠ ⟨s(x, z), k⟩ := by
      intro eq
      have pair : s(x, y) = s(x, z) := congrArg Subtype.val eq
      have hit : y ∈ s(x, z) := by rw [← pair]; simp
      exact ne ((Sym2.mem_iff.mp hit).resolve_left h.ne.symm)
    have adj := lineGraph_adj_iff_exists.mpr ⟨distinct, x, by simp, by simp⟩
    exact f.valid adj (hy.trans hz.symm)
  color := by
    rintro c d x y ⟨_, hc⟩ ⟨_, hd⟩
    exact hc.symm.trans hd

variable [Fintype V] [DecidableRel G.Adj]

theorem vizing_classes (hp : ∀ x, G.degree x + 1 ≤ p) :
    ∃ A : Classes G (Fin p), ∀ x y, G.Adj x y → ∃ c, A.edge c x y := by
  have enough : G.lineGraph.Colorable p := by
    by_cases nonempty : Nonempty V
    · have upper := G.maxDegree_le_of_forall_degree_le (p - 1) (fun x => by
        have := hp x
        omega)
      have := hp nonempty.some
      exact Colorable.mono (by omega) (LeanPool.Vizing.lineGraph_colorable G)
    · have empty (e : G.edgeSet) : False := by
        obtain ⟨⟨x, y⟩, _⟩ := e
        exact nonempty ⟨x⟩
      exact ⟨Coloring.mk (fun e => (empty e).elim) (fun {e _} _ => (empty e).elim)⟩
  obtain ⟨f⟩ := enough
  exact ⟨Classes.ofLineColoring f, fun _ _ h => ⟨_, h, rfl⟩⟩

theorem Classes.free_card_of_cover [Fintype C] (A : Classes G C)
    (cover : ∀ x y, G.Adj x y → ∃ c, A.edge c x y) (x : V) :
    G.degree x + (univ.filter fun c => A.free c x).card = Fintype.card C := by
  have zero : A.remainder.degree x = 0 := by
    rw [← card_neighborFinset_eq_degree, card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro y hy
    rw [mem_neighborFinset, A.remainder_adj] at hy
    obtain ⟨c, edge⟩ := cover x y hy.1
    exact hy.2 c edge
  exact (A.remainder_degree x).symm.trans (by rw [zero, zero_add])

theorem Classes.two_free (A : Classes G (Fin p))
    (cover : ∀ x y, G.Adj x y → ∃ c, A.edge c x y) (x : V) (degree : G.degree x + 2 = p) :
    (univ.filter fun c => A.free c x).card = 2 := by
  have count := A.free_card_of_cover cover x
  rw [Fintype.card_fin] at count
  exact Nat.add_left_cancel (count.trans degree.symm)

end TotalColoring.Oriented.System
