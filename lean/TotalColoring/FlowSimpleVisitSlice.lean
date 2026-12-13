import TotalColoring.FlowSimple
import TotalColoring.EdgeLoad

/-! Section 7. Charge deleted transitions at a fixed length. The
stopped-walk deletion recurrence applies to these lengths because
the total weight of each continuation is at most one. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {M A D E : Matrix V V ℝ}

noncomputable def sliceRow (M A : Matrix V V ℝ) (k : ℕ) (B : Finset V) (x : V) :=
  ∑ y, slice M A k B x y

theorem sliceRow_step (M A : Matrix V V ℝ) (k : ℕ) (B : Finset V) (x : V) :
    sliceRow M A (k + 1) B x =
      ∑ z, avoid M B x z * (A *ᵥ sliceRow M A k (insert x (insert z B))) z := by
  simp only [sliceRow, slice, front, Matrix.of_apply, mulVec, dotProduct, mul_sum, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem sliceRow_le (hm : Kernel M) (ha : Kernel A) (k : ℕ) (B : Finset V) (x : V) :
    sliceRow M A k B x ≤ 1 := by
  induction k generalizing B x with
  | zero =>
    exact (sum_le_sum fun y _ => avoid_le hm B x y).trans (hm.row x)
  | succ k ih =>
    rw [sliceRow_step]
    refine le_trans (sum_le_sum ?_) (hm.row x)
    intro z _
    exact (mul_le_of_le_one_right (avoid_nonneg hm B x z)
      (ha.apply_cap zero_le_one (ih (insert x (insert z B))) z)).trans (avoid_le hm B x z)

theorem Deletion.slice_cost (h : Deletion M A D E 0) (k : ℕ) (B : Finset V) (x : V) :
    sliceRow M A k B x - sliceRow D E k B x ≤ cost M A D E k x := by
  induction k generalizing B x with
  | zero =>
    simp only [sliceRow, slice, base, Matrix.of_apply, cost, removed, ← sum_sub_distrib]
    apply sum_le_sum
    intro z _
    unfold avoid
    split
    · simpa using sub_nonneg.mpr (h.dm x z)
    · exact le_rfl
  | succ k ih =>
    rw [sliceRow_step, sliceRow_step, cost, Pi.add_apply]
    change _ ≤ (∑ z, (M x z - D x z)) +
      ∑ z, M x z * (removed A E z + (A *ᵥ cost M A D E k) z)
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    let T := insert x (insert z B)
    have cap := sliceRow_le h.hm h.ha k T
    have row := h.ha.apply_cap zero_le_one cap z
    have step := h.jump (ih T) cap z
    rw [add_sub_add_left_eq_sub] at step
    have nn := add_nonneg (h.ra z) (h.ha.positive (h.positive k) z)
    unfold avoid
    split
    · simp only [zero_mul, sub_zero]
      exact add_nonneg (sub_nonneg.mpr (h.dm x z)) (mul_nonneg (h.hm.nn x z) nn)
    · linarith only [mul_le_of_le_one_right (sub_nonneg.mpr (h.dm x z)) row,
        mul_le_mul_of_nonneg_left step (h.hd x z), mul_le_mul_of_nonneg_right (h.dm x z) nn]

omit [DecidableEq V] in
theorem pair_deletion (hm : Kernel M) (ha : Kernel A) (m a : V → V → Prop) :
    Deletion M A (mask M m) (mask A a) 0 :=
  mask_deletion ⟨hm.nn, ha.nn, fun _ => le_rfl, hm.row, fun x => by simpa using ha.row x⟩
    hm ha m a

theorem marked_slice (hm : Kernel M) (ha : Kernel A) (m a : V → V → Prop)
    (k : ℕ) (B : Finset V) (z : V) :
    (∑ y, ∑ j : Jumps V k,
      if hits m a k z y j then weight M A k B z y j else 0) ≤
      cost M A (mask M m) (mask A a) k z := by
  refine le_trans (le_of_eq ?_) ((pair_deletion hm ha m a).slice_cost k B z)
  simp only [sliceRow, ← sum_weight, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
  rw [weight_mask]
  split <;> simp

end TotalColoring.StoppedWalk
