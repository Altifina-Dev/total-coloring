import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Distribute an integer total by quotient and remainder. No order on
the representatives is required. -/

namespace MultiTotal.Group

open Finset
open scoped Classical

structure Bins {C : Type} [Fintype C] (z : ℕ) (f : C → ℕ) : Prop where
  total : ∑ x, f x = z
  low : ∀ x, z / Fintype.card C ≤ f x
  high : ∀ x, f x ≤ z / Fintype.card C + 1

theorem distribute (C : Type) [Fintype C] (pos : 0 < Fintype.card C) (z : ℕ) :
    ∃ f : C → ℕ, Bins z f := by
  obtain ⟨A,_,card⟩ := exists_subset_card_eq (s := (univ : Finset C))
    (n := z % Fintype.card C) (by rw [card_univ]; exact (Nat.mod_lt z pos).le)
  refine ⟨fun x => z / Fintype.card C + if x ∈ A then 1 else 0,?_,?_,?_⟩
  · have eq : (univ.filter fun x => x ∈ A) = A := by ext; simp
    rw [sum_add_distrib,← sum_filter,eq,sum_const,sum_const,card_univ,card,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,mul_one]
    exact Nat.div_add_mod z _
  · intro x
    exact Nat.le_add_right _ _
  · intro x
    split <;> omega

namespace Bins

variable {C : Type} [Fintype C] {z p : ℕ} {f : C → ℕ} (a : Bins z f)

include a

theorem near (x y : C) : f x ≤ f y + 1 :=
  (a.high x).trans (Nat.add_le_add_right (a.low y) 1)

theorem positive (enough : Fintype.card C ≤ z) (x : C) : 1 ≤ f x := by
  have pos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨x⟩
  exact (Nat.div_pos enough pos).trans_le (a.low x)

theorem size (big : 1000 ≤ Fintype.card C) (small : 100 * Fintype.card C ≤ p)
    (bound : z ≤ p) (x : C) : 500 * f x ≤ p := by
  have le : 1000 * f x ≤ z + Fintype.card C := by
    refine (Nat.mul_le_mul big (a.high x)).trans ?_
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le z _) _
  omega

end Bins
end MultiTotal.Group
