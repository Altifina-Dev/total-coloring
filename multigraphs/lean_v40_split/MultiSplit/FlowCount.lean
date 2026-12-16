import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A vertex touched by a fractional circulation cannot have exactly
one fractional incidence. Loops contribute once in each direction. -/

namespace MultiTotal.Division.Circulation

open Finset
open scoped Classical
noncomputable section

variable {I E : Type} [DecidableEq I]

def degree (s t : E → I) (F : Finset E) (i : I) : ℕ :=
  (F.filter fun e => s e = i).card + (F.filter fun e => t e = i).card

def active [Fintype I] (s t : E → I) (F : Finset E) : Finset I :=
  univ.filter fun i => 0 < degree s t F i

variable [Fintype E]

def mass (s : E → I) (x : E → ℝ) (i : I) : ℝ :=
  ∑ e, if s e = i then x e else 0

theorem mass_nat (s : E → I) (q : E → ℕ) (i : I) :
    mass s (fun e => q e) i = ((∑ e, if s e = i then q e else 0 : ℕ) : ℝ) := by
  rw [mass, Nat.cast_sum]
  exact sum_congr rfl fun e _ => by by_cases h : s e = i <;> simp [h]

private theorem residual (s : E → I) (x : E → ℝ) (q : E → ℕ) (F : Finset E)
    (fixed : ∀ e ∉ F, x e = q e) (i : I) :
    mass s x i = ((∑ e, if s e = i then q e else 0 : ℕ) : ℝ) +
      ∑ e ∈ F.filter (fun e => s e = i), (x e - q e) := by
  rw [← mass_nat, sum_filter, sum_subset (subset_univ F)
    (fun e _ h => by rw [fixed e h, sub_self, ite_self])]
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun e _ => by by_cases h : s e = i <;> simp [h]

private theorem single (s t : E → I) (x : E → ℝ) (q : E → ℕ) (F : Finset E)
    (box : ∀ e ∈ F, (q e : ℝ) < x e ∧ x e < (q e : ℝ) + 1)
    (fixed : ∀ e ∉ F, x e = q e) (i : I) (balance : mass s x i = mass t x i)
    (one : (F.filter fun e => s e = i).card = 1)
    (none : (F.filter fun e => t e = i).card = 0) : False := by
  obtain ⟨e, uniq⟩ := card_eq_one.mp one
  have he : e ∈ F := (mem_filter.mp (uniq.symm ▸ mem_singleton_self e :
    e ∈ F.filter fun a => s a = i)).1
  rw [residual s x q F fixed, residual t x q F fixed, uniq, card_eq_zero.mp none,
    sum_singleton, sum_empty, add_zero] at balance
  let a := ∑ e, if s e = i then q e else 0
  let b := ∑ e, if t e = i then q e else 0
  change (a : ℝ) + (x e - q e) = b at balance
  obtain ⟨lo, hi⟩ := box e he
  have lt : a < b := Nat.cast_lt (α := ℝ) |>.mp (by linarith only [balance, lo])
  have step : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b from lt)
  linarith only [balance, hi, step]

theorem active_bound [Fintype I] (s t : E → I) (x : E → ℝ) (q : E → ℕ) (F : Finset E)
    (box : ∀ e ∈ F, (q e : ℝ) < x e ∧ x e < (q e : ℝ) + 1)
    (fixed : ∀ e ∉ F, x e = q e) (balance : ∀ i, mass s x i = mass t x i) :
    (active s t F).card ≤ F.card := by
  have low (i : I) (hi : i ∈ active s t F) : 2 ≤ degree s t F i := by
    have pos := (mem_filter.mp hi).2
    have a := single s t x q F box fixed i (balance i)
    have b := single t s x q F box fixed i (balance i).symm
    unfold degree at pos ⊢
    by_contra h
    by_cases zero : (F.filter fun e => s e = i).card = 0
    · exact b (by omega) zero
    exact a (by omega) (by omega)
  have count : (∑ _i ∈ active s t F, 2 : ℕ) ≤ ∑ i, degree s t F i :=
    (sum_le_sum low).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Nat.zero_le _))
  simp only [degree, sum_const, smul_eq_mul, sum_add_distrib,
    sum_card_fiberwise_eq_card_filter, mem_univ, filter_true] at count
  omega

end
end MultiTotal.Division.Circulation
