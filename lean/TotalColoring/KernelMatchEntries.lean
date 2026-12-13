import TotalColoring.BalanceTests
import TotalColoring.Energy

/-! Section 7. A matching edge has weight one. The additional
entries join free vertices in opposite parts, with the same
denominator in both directions. -/

namespace TotalColoring.Host.Parts

open Finset Matrix
open scoped Classical
noncomputable section

variable {V I C : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℝ} {d : ℕ} {F : SimpleGraph (P.Vertex G L d)}
    (B : Oriented.System.Classes F C) (c : C)

def freePart (i : I) := (P.originalPart G L d i).filter (B.free c)

def freeCount (i : I) : ℝ := (P.freePart G B c i).card

theorem freeCount_nonneg (i : I) : 0 ≤ P.freeCount G B c i := Nat.cast_nonneg _

theorem freeCount_eq (i : I) :
    P.freeCount G B c i = ((P.part i).card : ℝ) - B.count c (P.originalPart G L d i) := by
  rw [B.count_eq, originalPart, card_map, sub_sub_cancel]
  rfl

theorem freeCount_difference (i j : I) :
    P.freeCount G B c j - P.freeCount G B c i =
      B.discrepancy (P.originalPart G L d i) (P.originalPart G L d j) c := by
  rw [P.freeCount_eq, P.freeCount_eq, Oriented.System.Classes.discrepancy]
  simp only [originalPart, card_map]
  ring

def shortcut (x y : P.Vertex G L d) :=
  ∃ i, P.opposite i ≠ i ∧ x ∈ P.freePart G B c i ∧ y ∈ P.freePart G B c (P.opposite i)

def matching : Matrix (P.Vertex G L d) (P.Vertex G L d) ℝ := Matrix.of fun x y =>
  if B.edge c x y then 1
  else if h : P.shortcut G B c x y then
    1 / max (P.freeCount G B c h.choose) (P.freeCount G B c (P.opposite h.choose))
  else 0

variable {i : I} {x y : P.Vertex G L d}

theorem matching_nn (x y : P.Vertex G L d) : 0 ≤ P.matching G B c x y := by
  rw [matching, of_apply]
  split
  · exact zero_le_one
  split
  · exact div_nonneg zero_le_one (le_max_of_le_left (P.freeCount_nonneg G B c _))
  · exact le_rfl

theorem matching_edge (edge : B.edge c x y) : P.matching G B c x y = 1 := by
  rw [matching, of_apply, ite_eq_left edge]

theorem matching_shortcut (paired : P.opposite i ≠ i) (hx : x ∈ P.originalPart G L d i)
    (hy : y ∈ P.originalPart G L d (P.opposite i)) (fx : B.free c x) (fy : B.free c y) :
    P.matching G B c x y = 1 / max (P.freeCount G B c i) (P.freeCount G B c (P.opposite i)) := by
  have h : P.shortcut G B c x y :=
    ⟨i, paired, mem_filter.mpr ⟨hx, fx⟩, mem_filter.mpr ⟨hy, fy⟩⟩
  have eq : h.choose = i :=
    P.originalPart_unique G L d (mem_filter.mp h.choose_spec.2.1).1 hx
  rw [matching, of_apply, ite_eq_right (fx y), dite_eq_left h, eq]

theorem matching_pos (pos : 0 < P.matching G B c x y) :
    B.edge c x y ∨ ∃ i, P.opposite i ≠ i ∧ x ∈ P.originalPart G L d i ∧
      y ∈ P.originalPart G L d (P.opposite i) ∧ B.free c x ∧ B.free c y := by
  rw [matching, of_apply] at pos
  split at pos
  next e => exact .inl e
  split at pos
  next h =>
    obtain ⟨j, paired, hx, hy⟩ := h
    obtain ⟨left, fx⟩ := mem_filter.mp hx
    obtain ⟨right, fy⟩ := mem_filter.mp hy
    exact .inr ⟨j, paired, left, right, fx, fy⟩
  exact (lt_irrefl _ pos).elim

theorem matching_sym : (P.matching G B c)ᵀ = P.matching G B c := by
  have le (x y) : P.matching G B c x y ≤ P.matching G B c y x := by
    rcases lt_or_ge 0 (P.matching G B c x y) with pos | small
    · rcases P.matching_pos G B c pos with edge | ⟨i, paired, hx, hy, fx, fy⟩
      · rw [P.matching_edge G B c edge, P.matching_edge G B c (B.symm edge)]
      · have rev : P.opposite (P.opposite i) ≠ P.opposite i := P.inv.injective.ne paired
        have back : x ∈ P.originalPart G L d (P.opposite (P.opposite i)) := by rwa [P.inv]
        rw [P.matching_shortcut G B c paired hx hy fx fy,
          P.matching_shortcut G B c rev hy back fy fx, P.inv, max_comm]
    · exact small.trans (P.matching_nn G B c y x)
  ext x y
  exact le_antisymm (le y x) (le x y)

end
end TotalColoring.Host.Parts
