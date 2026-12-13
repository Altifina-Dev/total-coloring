import TotalColoring.BalanceGrouping
import TotalColoring.Energy

/-! Section 7. A shortcut joins original vertices of opposite parts.
Dividing by the larger total deficit makes the completion symmetric
without exceeding the missing mass at either end. -/

namespace TotalColoring.Host.Parts

open Finset Matrix StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {L : ℝ} {d : ℕ} (F : Matrix (P.Vertex G L d) (P.Vertex G L d) ℝ)

def jumpDeficit (i : I) := ∑ x ∈ P.originalPart G L d i, (1 - ∑ y, F x y)

def jumpMax (i : I) := max (P.jumpDeficit G F i) (P.jumpDeficit G F (P.opposite i))

theorem jumpDeficit_eq (i : I) :
    P.jumpDeficit G F i = ((P.part i).card : ℝ) - ∑ x ∈ P.originalPart G L d i, ∑ y, F x y := by
  rw [jumpDeficit, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, originalPart, card_map]

theorem jumpDeficit_nonneg (hF : Kernel F) (i : I) : 0 ≤ P.jumpDeficit G F i :=
  sum_nonneg fun x _ => sub_nonneg.mpr (hF.row x)

theorem jumpMax_nonneg (hF : Kernel F) (i : I) : 0 ≤ P.jumpMax G F i :=
  le_max_of_le_left (P.jumpDeficit_nonneg G F hF i)

theorem jumpMax_opposite (i : I) : P.jumpMax G F (P.opposite i) = P.jumpMax G F i := by
  rw [jumpMax, jumpMax, P.inv, max_comm]

def jumpShortcut : Matrix (P.Vertex G L d) (P.Vertex G L d) ℝ := Matrix.of fun x y =>
  if h : ∃ i, P.opposite i ≠ i ∧ x ∈ P.originalPart G L d i ∧
      y ∈ P.originalPart G L d (P.opposite i) then
    (1 - ∑ z, F x z) * (1 - ∑ z, F y z) / P.jumpMax G F h.choose
  else 0

variable {i : I} {x y : P.Vertex G L d}

theorem jumpShortcut_eq (paired : P.opposite i ≠ i) (hx : x ∈ P.originalPart G L d i)
    (hy : y ∈ P.originalPart G L d (P.opposite i)) :
    P.jumpShortcut G F x y = (1 - ∑ z, F x z) * (1 - ∑ z, F y z) / P.jumpMax G F i := by
  have h : ∃ j, P.opposite j ≠ j ∧ x ∈ P.originalPart G L d j ∧
      y ∈ P.originalPart G L d (P.opposite j) := ⟨i, paired, hx, hy⟩
  have eq : h.choose = i := P.originalPart_unique G L d h.choose_spec.2.1 hx
  rw [jumpShortcut, of_apply, dite_eq_left h, eq]

theorem jumpShortcut_ne (ne : P.jumpShortcut G F x y ≠ 0) :
    ∃ i, P.opposite i ≠ i ∧ x ∈ P.originalPart G L d i ∧
      y ∈ P.originalPart G L d (P.opposite i) := by
  by_contra miss
  rw [jumpShortcut, of_apply, dite_eq_right miss] at ne
  exact ne rfl

theorem jumpShortcut_pos (pos : 0 < P.jumpShortcut G F x y) :
    ∃ i, P.opposite i ≠ i ∧ x ∈ P.originalPart G L d i ∧
      y ∈ P.originalPart G L d (P.opposite i) :=
  P.jumpShortcut_ne G F pos.ne'

theorem jumpShortcut_nn (hF : Kernel F) (x y : P.Vertex G L d) : 0 ≤ P.jumpShortcut G F x y := by
  by_cases zero : P.jumpShortcut G F x y = 0
  · exact zero.ge
  obtain ⟨i, paired, hx, hy⟩ := P.jumpShortcut_ne G F zero
  rw [P.jumpShortcut_eq G F paired hx hy]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hF.row x)) (sub_nonneg.mpr (hF.row y)))
    (P.jumpMax_nonneg G F hF i)

theorem jumpShortcut_sym : (P.jumpShortcut G F)ᵀ = P.jumpShortcut G F := by
  have same {x y} (ne : P.jumpShortcut G F x y ≠ 0) :
      P.jumpShortcut G F x y = P.jumpShortcut G F y x := by
    obtain ⟨i, paired, hx, hy⟩ := P.jumpShortcut_ne G F ne
    have rev : P.opposite (P.opposite i) ≠ P.opposite i := P.inv.injective.ne paired
    have back : x ∈ P.originalPart G L d (P.opposite (P.opposite i)) := by rwa [P.inv]
    rw [P.jumpShortcut_eq G F paired hx hy, P.jumpShortcut_eq G F rev hy back,
      P.jumpMax_opposite, mul_comm]
  ext x y
  rw [transpose_apply]
  by_cases a : P.jumpShortcut G F y x = 0
  · by_cases b : P.jumpShortcut G F x y = 0
    · exact a.trans b.symm
    · exact (same b).symm
  · exact same a

theorem jumpShortcut_off (away : ∀ i, P.opposite i ≠ i → x ∉ P.originalPart G L d i)
    (y : P.Vertex G L d) : P.jumpShortcut G F x y = 0 := by
  by_contra ne
  obtain ⟨i, paired, hx, _⟩ := P.jumpShortcut_ne G F ne
  exact away i paired hx

theorem jumpShortcut_zero (away : ∀ i, P.opposite i ≠ i → x ∉ P.originalPart G L d i) :
    ∑ y, P.jumpShortcut G F x y = 0 :=
  sum_eq_zero fun y _ => P.jumpShortcut_off G F away y

theorem jumpShortcut_row (paired : P.opposite i ≠ i) (hx : x ∈ P.originalPart G L d i) :
    ∑ y, P.jumpShortcut G F x y =
      (1 - ∑ y, F x y) * P.jumpDeficit G F (P.opposite i) / P.jumpMax G F i := by
  rw [← sum_subset (subset_univ (P.originalPart G L d (P.opposite i))) ?_]
  · rw [jumpDeficit, mul_sum, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun y hy => by rw [P.jumpShortcut_eq G F paired hx hy, div_eq_mul_inv]
  · intro y _ miss
    by_contra ne
    obtain ⟨j, _, xj, yj⟩ := P.jumpShortcut_ne G F ne
    exact miss ((P.originalPart_unique G L d xj hx) ▸ yj)

theorem jump_row (paired : P.opposite i ≠ i) (hx : x ∈ P.originalPart G L d i) :
    ∑ y, (F + P.jumpShortcut G F) x y =
      (∑ y, F x y) + (1 - ∑ y, F x y) * P.jumpDeficit G F (P.opposite i) / P.jumpMax G F i := by
  simp only [Matrix.add_apply, sum_add_distrib, P.jumpShortcut_row G F paired hx]

theorem jump_kernel (hF : Kernel F) : Kernel (F + P.jumpShortcut G F) := by
  refine ⟨fun x y => add_nonneg (hF.nn x y) (P.jumpShortcut_nn G F hF x y), ?_, fun x => ?_⟩
  · rw [transpose_add, hF.sym, P.jumpShortcut_sym]
  by_cases hit : ∃ i, P.opposite i ≠ i ∧ x ∈ P.originalPart G L d i
  · obtain ⟨i, paired, hx⟩ := hit
    rw [P.jump_row G F paired hx, mul_div_assoc]
    have share : P.jumpDeficit G F (P.opposite i) / P.jumpMax G F i ≤ 1 :=
      div_le_one_of_le₀ (le_max_right _ _) (P.jumpMax_nonneg G F hF i)
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr (hF.row x)) share]
  · have away (i : I) (paired : P.opposite i ≠ i) (hx : x ∈ P.originalPart G L d i) :=
      hit ⟨i, paired, hx⟩
    simp only [Matrix.add_apply, sum_add_distrib, P.jumpShortcut_zero G F away, add_zero]
    exact hF.row x

end
end TotalColoring.Host.Parts
