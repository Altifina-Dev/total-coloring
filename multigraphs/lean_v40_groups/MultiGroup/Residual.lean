import MultiGroup.Pairing
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The interval for residual degrees places every one below half the
total as soon as there are four or more representatives. -/

namespace MultiTotal.Group

open Finset

variable {V : Type} [Fintype V] {p : ℕ}

theorem residual_cap (a : V → ℕ) (size : 4 ≤ Fintype.card V)
    (bounds : ∀ x, 7 * p ≤ 100 * a x ∧ 100 * a x ≤ 12 * p) (x : V) :
    2 * a x ≤ ∑ y, a y := by
  have low := sum_le_sum (s := univ) (fun y _ => (bounds y).1)
  rw [sum_const,card_univ,Nat.nsmul_eq_mul,← Finset.mul_sum] at low
  have total := (Nat.mul_le_mul_right (7 * p) size).trans low
  have high := (bounds x).2
  omega

theorem realize_residual (a : V → ℕ) (size : 4 ≤ Fintype.card V)
    (parity : Even (∑ x, a x))
    (bounds : ∀ x, 7 * p ≤ 100 * a x ∧ 100 * a x ≤ 12 * p) :
    ∃ (E : Type) (_ : Fintype E) (H : Graph V E), ∀ v, H.deg v = a v :=
  realize_degrees a parity (residual_cap a size bounds)

end MultiTotal.Group
