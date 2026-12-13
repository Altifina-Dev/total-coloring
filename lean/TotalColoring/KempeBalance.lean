import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic minimization for boundary counts. A two-color change
keeps every new count between the two old counts. At a gap of at least
three, moving the larger count down by one or two gives a strict
decrease. The set of states need only be nonempty. -/

namespace TotalColoring.Kempe

open Finset
open scoped Classical

variable {Ω I C : Type*}

structure Adjustment (h : Ω → I → C → ℕ) (z z' : Ω) (a b : C) : Prop where
  fixed : ∀ j c, c ≠ a → c ≠ b → h z' j c = h z j c
  total : ∀ j, h z' j a + h z' j b = h z j a + h z j b
  between : ∀ j, min (h z j a) (h z j b) ≤ h z' j a ∧
    h z' j a ≤ max (h z j a) (h z j b)
  change : ∀ j, h z j a ≤ h z' j a + 2 ∧ h z' j a ≤ h z j a + 2

private theorem squares {x y u v : ℕ} (total : u + v = x + y) (low : y ≤ u) (high : u ≤ x) :
    u ^ 2 + v ^ 2 + 2 * (x - u) * (u - y) = x ^ 2 + y ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le high
  have hv : v = y + d := by omega
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le low
  rw [hv, show y + e + d - (y + e) = d by omega, show y + e - y = e by omega]
  ring

private theorem squares_le {x y u v : ℕ} (total : u + v = x + y)
    (between : min x y ≤ u ∧ u ≤ max x y) : u ^ 2 + v ^ 2 ≤ x ^ 2 + y ^ 2 := by
  rcases le_total y x with h | h
  · rw [min_eq_right h, max_eq_left h] at between
    exact (Nat.le_add_right _ _).trans_eq (squares total between.1 between.2)
  · rw [min_eq_left h, max_eq_right h] at between
    rw [add_comm (x ^ 2)]
    exact (Nat.le_add_right _ _).trans_eq
      (squares (total.trans (add_comm _ _)) between.1 between.2)

variable [Fintype C] {h : Ω → I → C → ℕ} {z z' : Ω} {a b : C}

private theorem Adjustment.row (step : Adjustment h z z' a b) (ne : a ≠ b) (j : I) :
    (∑ c, h z' j c ^ 2) + (h z j a ^ 2 + h z j b ^ 2) =
      (∑ c, h z j c ^ 2) + (h z' j a ^ 2 + h z' j b ^ 2) := by
  let pair : Finset C := {a, b}
  have rest : (∑ c ∈ pairᶜ, h z' j c ^ 2) = ∑ c ∈ pairᶜ, h z j c ^ 2 := by
    apply sum_congr rfl
    intro c hc
    simp only [pair, mem_compl, mem_insert, mem_singleton, not_or] at hc
    rw [step.fixed j c hc.1 hc.2]
  rw [← sum_add_sum_compl pair (fun c => h z' j c ^ 2),
    ← sum_add_sum_compl pair (fun c => h z j c ^ 2), rest]
  unfold pair
  rw [sum_pair ne, sum_pair ne]
  ac_rfl

theorem balance [Nonempty Ω] [Fintype I] (h : Ω → I → C → ℕ)
    (move : ∀ z i a b, h z i b + 3 ≤ h z i a →
      ∃ z', Adjustment h z z' a b ∧ h z' i a < h z i a) :
    ∃ z, ∀ i a b, h z i a ≤ h z i b + 2 := by
  let energy (z : Ω) := ∑ j, ∑ c, h z j c ^ 2
  have attained : ∃ n : ℕ, ∃ z, energy z = n := ⟨_, Classical.arbitrary Ω, rfl⟩
  obtain ⟨z, hz⟩ := Nat.find_spec attained
  refine ⟨z, ?_⟩
  intro i a b
  by_contra fail
  have gap : h z i b + 3 ≤ h z i a := by omega
  have ne : a ≠ b := by rintro rfl; omega
  obtain ⟨z', step, less⟩ := move z i a b gap
  have weak (j : I) : (∑ c, h z' j c ^ 2) ≤ ∑ c, h z j c ^ 2 := by
    have := step.row ne j
    have := squares_le (step.total j) (step.between j)
    omega
  have strict : (∑ c, h z' i c ^ 2) < ∑ c, h z i c ^ 2 := by
    have cap := (step.change i).1
    have above : h z i b < h z' i a := by omega
    have dec := squares (step.total i) above.le less.le
    have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (Nat.sub_pos_of_lt less))
      (Nat.sub_pos_of_lt above)
    have := step.row ne i
    omega
  have drop : energy z' < energy z := sum_lt_sum (fun j _ => weak j) ⟨i, mem_univ _, strict⟩
  rw [hz] at drop
  exact Nat.find_min attained drop ⟨z', rfl⟩

end TotalColoring.Kempe
