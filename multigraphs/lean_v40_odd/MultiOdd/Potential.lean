import MultiTotal.Counts
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! The odd-set inequality is equivalent to a lower bound on
the sum of the slack and the number of crossing edge names. -/

namespace MultiTotal.Odd

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)

def slack (x : V) : ℝ := (p:ℝ) - G.deg x

def phi (U : Finset V) : ℝ :=
  (∑ x ∈ U, slack G p x) + (G.boundary U).card

theorem phi_eq (U : Finset V) :
    phi G p U = (p:ℝ) * U.card - 2 * (G.inside U).card := by
  have eq := congrArg (Nat.cast : ℕ → ℝ) (G.sum_inside U)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at eq
  simp only [phi,slack,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [eq]

theorem test {U : Finset V} (pos : 1 ≤ U.card) :
    (p:ℝ) ≤ phi G p U ↔ 2 * (G.inside U).card ≤ p * (U.card - 1) := by
  rw [phi_eq]
  have cast : ((p * (U.card - 1) : ℕ):ℝ) = (p:ℝ) * U.card - p := by
    rw [Nat.cast_mul,Nat.cast_sub pos,Nat.cast_one,mul_sub,mul_one]
  rw [← Nat.cast_le (α := ℝ) (m := 2 * (G.inside U).card),cast,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> intro h <;> linarith only [h]

theorem slack_one (deg : ∀ x, G.deg x + 1 ≤ p) (x : V) : 1 ≤ slack G p x := by
  rw [slack,le_sub_iff_add_le,add_comm]
  exact_mod_cast deg x

theorem slack_sum (deg : ∀ x, G.deg x + 1 ≤ p) (U : Finset V) :
    (U.card:ℝ) ≤ ∑ x ∈ U, slack G p x := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := U) (fun x _ => slack_one G p deg x)

theorem large (deg : ∀ x, G.deg x + 1 ≤ p) {U : Finset V} (big : p ≤ U.card) :
    (p:ℝ) ≤ phi G p U :=
  (Nat.cast_le.mpr big).trans ((slack_sum G p deg U).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _)))

def Thin (Y : Finset V) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, (G.bundle x y).card ≤ 2

theorem Thin.mono {G : Graph V E} {Y U : Finset V} (h : Thin G Y) (sub : U ⊆ Y) :
    Thin G U := fun x hx y hy => h x (sub hx) y (sub hy)

theorem Thin.incident {G : Graph V E} {U : Finset V} (h : Thin G U) {x : V}
    (hx : x ∈ U) : (G.star (G.inside U) x).card ≤ (U.card - 1) * 2 := by
  rw [G.star_inside hx]
  exact (sum_le_sum (s := U.erase x) (g := fun _ => 2)
    (fun y hy => h x hx y (mem_erase.mp hy).2)).trans_eq (by simp [card_erase_of_mem hx])

theorem Thin.inside {G : Graph V E} {U : Finset V} (h : Thin G U) :
    2 * (G.inside U).card ≤ 2 * U.card * (U.card - 1) := by
  rw [← G.inside_twice]
  exact (sum_le_sum (s := U) (g := fun _ => (U.card - 1) * 2)
    (fun _ hx => h.incident hx)).trans_eq (by simp [mul_comm,mul_left_comm])

theorem short {U : Finset V} (thin : Thin G U) (pos : 1 ≤ U.card) (few : 2*U.card ≤ p) :
    (p:ℝ) ≤ phi G p U :=
  (test G p pos).mpr (thin.inside.trans (Nat.mul_le_mul_right _ few))

end
end MultiTotal.Odd
