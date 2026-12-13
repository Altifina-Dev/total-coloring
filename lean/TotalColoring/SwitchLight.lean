import TotalColoring.SwitchEnds
import TotalColoring.RouteJoint

/-! The load of the retained paths pays for the light contacts
at their real ends. The bound also holds when the same end occurs
more than once, since the contact weights are nonnegative. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical

variable {V C P Ω : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {S A U : Finset V} {n : ℕ} (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t θ ν : ℝ} (le : t ≤ θ) (pos : 0 ≤ ν)
    (K : Trial V C n → Ω → Prop) (z : Ω) (c : C) (s : P)

theorem realEnd_light (cover : ∀ x ∈ U, ∃ p, K p z ∧ p.1 = c ∧ RealEnd S p x) :
    (∑ x ∈ U, if weight s x ≤ θ then weight s x else 0) ≤
      (realContacts S n weight nn t θ ν le pos).load K c s θ z := by
  let E := realContacts (C := C) S n weight nn t θ ν le pos
  let f (x : V) := if weight s x ≤ θ then weight s x else 0
  let selected := univ.filter (fun p => K p z ∧ p.1 = c)
  have nonneg (x : V) : 0 ≤ f x := by
    unfold f
    split <;> first | exact nn s x | exact le_rfl
  calc
    _ ≤ ∑ x ∈ U, ∑ p ∈ selected, if x ∈ E.ends p then f x else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨p, hp, col, real, ends⟩ := cover x hx
      have hit : x ∈ E.ends p := mem_inter.mpr
        ⟨mem_insert.mpr (ends.imp_right mem_singleton.mpr), real⟩
      have member : p ∈ selected := mem_filter.mpr ⟨mem_univ _, hp, col⟩
      have bound := single_le_sum (f := fun q => if x ∈ E.ends q then f x else 0)
        (fun _ _ => by split <;> first | exact nonneg x | exact le_rfl) member
      rw [ite_eq_left hit] at bound
      exact bound
    _ ≤ ∑ p ∈ selected, ∑ x ∈ E.ends p, f x := by
      rw [sum_comm]
      apply sum_le_sum
      intro p _
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2)
        (fun x _ _ => nonneg x)
    _ = E.load K c s θ z := by
      unfold selected ContactData.load
      rw [sum_filter]
      exact sum_congr rfl fun p _ => ite_and (K p z) (p.1 = c) _ _

theorem realEnd_light_union (cover : ∀ x ∈ U, ∃ p, K p z ∧ p.1 = c ∧ RealEnd S p x)
    (previous : (∑ x ∈ A, if weight s x ≤ θ then weight s x else 0) ≤ ν)
    (load : (realContacts S n weight nn t θ ν le pos).load K c s θ z ≤ ν) :
    (∑ x ∈ A ∪ U, if weight s x ≤ θ then weight s x else 0) ≤ 2 * ν := by
  have ends := (realEnd_light weight nn le pos K z c s cover).trans load
  have shared : 0 ≤ ∑ x ∈ A ∩ U, if weight s x ≤ θ then weight s x else 0 :=
    sum_nonneg fun x _ => by split <;> first | exact nn s x | exact le_rfl
  rw [two_mul]
  exact (le_add_of_nonneg_right shared).trans (sum_union_inter.le.trans
    (add_le_add previous ends))

end TotalColoring.Oriented.System
