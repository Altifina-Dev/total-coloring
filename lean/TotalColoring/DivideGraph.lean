import TotalColoring.DivideSumBlocks
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Neighbor tests for a division of the palette. A refined color
can only retain edges within the same old color and the same half. -/

namespace TotalColoring.Divide

open Finset

variable {X C C' : Type} (J : SimpleGraph X) (e : X → C)

def cells : SimpleGraph X where
  Adj x y := J.Adj x y ∧ e x = e y
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1.ne rfl

theorem cells_adj (x y : X) : (cells J e).Adj x y ↔ J.Adj x y ∧ e x = e y := Iff.rfl

variable [DecidableRel J.Adj] [DecidableEq C]

instance cellsDecidable : DecidableRel (cells J e).Adj :=
  fun x y => inferInstanceAs (Decidable (J.Adj x y ∧ e x = e y))

noncomputable def neighborTest (x y : X) : ℝ := if (cells J e).Adj x y then 1 else 0

theorem neighborTest_bounds (x y : X) :
    0 ≤ neighborTest J e x y ∧ neighborTest J e x y ≤ 1 := by
  unfold neighborTest
  split <;> simp

section

variable [Fintype X]

theorem neighborTest_total (x : X) :
    ∑ y, neighborTest J e x y = ((cells J e).degree x : ℝ) := by
  have eq : univ.filter ((cells J e).Adj x) = (cells J e).neighborFinset x := by
    ext y
    simp
  unfold neighborTest
  rw [← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]

theorem neighborTest_inc [DecidableEq X] (x : X) (j : ℕ) :
    ((univ.filter fun i => x ∈ block (neighborTest J e i) j).card : ℝ) ≤
      (cells J e).degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  have pos : 0 < neighborTest J e i x :=
    lt_trans (by positivity) (mem_block.mp (mem_filter.mp hi).2).1
  rw [SimpleGraph.mem_neighborFinset]
  by_contra no
  rw [neighborTest, ite_eq_right (fun h => no h.symm)] at pos
  exact lt_irrefl _ pos

end

variable (e' : X → C') (tag : X → Bool)
  (split : ∀ x y, e' x = e' y → e x = e y ∧ tag x = tag y)

include split

theorem neighborTest_le [DecidableEq C'] (x y : X) :
    neighborTest J e' x y ≤ if tag y = tag x then neighborTest J e x y else 0 := by
  by_cases hit : (cells J e').Adj x y
  · obtain ⟨eq, same⟩ := split x y hit.2
    have old : (cells J e).Adj x y := ⟨hit.1, eq⟩
    rw [neighborTest, ite_eq_left hit, ite_eq_left same.symm, neighborTest, ite_eq_left old]
  · rw [neighborTest, ite_eq_right hit]
    split
    · exact (neighborTest_bounds J e x y).1
    · exact le_rfl

theorem neighbors_subset [Fintype X] [DecidableEq C'] (x : X) :
    (cells J e').neighborFinset x ⊆
      ((cells J e).neighborFinset x).filter (fun y => tag x = tag y) := by
  intro y hy
  rw [SimpleGraph.mem_neighborFinset] at hy
  obtain ⟨eq, same⟩ := split x y hy.2
  exact mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hy.1, eq⟩, same⟩

theorem degree_le_half [Fintype X] [DecidableEq C'] (x : X) :
    ((cells J e').degree x : ℝ) ≤
      ∑ y, if tag y = tag x then neighborTest J e x y else 0 := by
  rw [← neighborTest_total]
  exact sum_le_sum fun y _ => neighborTest_le J e e' tag split x y

end TotalColoring.Divide
