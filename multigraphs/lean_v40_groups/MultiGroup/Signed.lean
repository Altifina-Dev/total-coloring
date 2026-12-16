import MultiGroup.Slack
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Fintype.Card

/-!
The initial boundary counts differ by the degree times the side
imbalance. After subtracting the early incidences, the palette of
size d + 2 leaves two further copies of that imbalance in the
formula for the signed late count.
-/

namespace MultiTotal.Group

open Finset

def signedLate (p bA bB : ℕ) (s : ℤ) : ℤ := (bA : ℤ) - bB - (p : ℤ) * s

variable {C : Type} [Fintype C] {a b d bA bB p : ℕ} {s sF : ℤ}

theorem signed_identity_int (hA hB : C → ℕ)
    (total : (a : ℤ) - b = (d : ℤ) * s)
    (left : bA + ∑ c, hA c = a) (right : bB + ∑ c, hB c = b)
    (palette : p + Fintype.card C = d + 2) :
    signedLate p bA bB s = -2 * s - ∑ c, ((hA c : ℤ) - hB c - s) := by
  have bal := congrArg (fun n : ℕ => (n : ℤ) * s) palette
  have l := congrArg (Nat.cast : ℕ → ℤ) left
  have r := congrArg (Nat.cast : ℕ → ℤ) right
  simp only [signedLate,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum] at l r bal
  linarith only [l,r,total,bal]

theorem signed_identity (hA hB : C → ℕ) (f : C → ℝ)
    (total : (a : ℤ) - b = (d : ℤ) * s)
    (left : bA + ∑ c, hA c = a) (right : bB + ∑ c, hB c = b)
    (palette : p + Fintype.card C = d + 2)
    (early : ∀ c, f c = (hA c : ℝ) - hB c - s) :
    (signedLate p bA bB s : ℝ) = -2 * (s : ℝ) - ∑ c, f c := by
  rw [signed_identity_int hA hB total left right palette]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_sum,
    Int.cast_natCast,early]

variable {m κ δ η γ err : ℝ}

theorem signed_bound (f : C → ℝ)
    (id : (sF : ℝ) = -2 * (s : ℝ) - ∑ c, f c) (size : |(s : ℝ)| ≤ η * d)
    (imbalance : |∑ c, f c| ≤ (κ + 4 * δ) * m + 20 * η * d + err)
    (tail : err ≤ η * d) :
    |(sF : ℝ)| ≤ (κ + 4 * δ) * m + 23 * η * d := by
  rw [id]
  obtain ⟨le,ge⟩ := abs_le.mp size
  obtain ⟨lo,hi⟩ := abs_le.mp imbalance
  rw [abs_le]
  constructor <;> linarith only [le,ge,lo,hi,tail]

theorem signed_scale
    (bound : |(sF : ℝ)| ≤ (κ + 4 * δ) * m + 23 * η * d)
    (gp : 0 < γ) (gl : γ ≤ 1) (tiny : η ≤ γ^4 / 10^12)
    (cost : κ + 4 * δ ≤ γ / 10000) (low : γ * d ≤ p)
    (mn : 0 ≤ m) (md : m ≤ d) :
    100 * |(sF : ℝ)| ≤ (p : ℝ) / 2 := by
  have power : γ^4 ≤ γ := pow_le_of_le_one gp.le gl (by decide)
  have eta : η ≤ γ / 10^12 := by linarith only [tiny,power]
  have first := mul_le_mul_of_nonneg_right cost mn
  have second := mul_le_mul_of_nonneg_left md gp.le
  have third := mul_le_mul_of_nonneg_right eta (Nat.cast_nonneg (α := ℝ) d)
  linarith only [first,second,third,low,bound,Nat.cast_nonneg (α := ℝ) p]

theorem signed_small
    (bound : |(sF : ℝ)| ≤ (κ + 4 * δ) * m + 23 * η * d)
    (gp : 0 < γ) (gl : γ ≤ 1) (tiny : η ≤ γ^4 / 10^12)
    (cost : κ + 4 * δ ≤ γ / 10000) (low : γ * d ≤ p)
    (mn : 0 ≤ m) (md : m ≤ d) :
    100 * |sF| ≤ p := by
  have h := signed_scale bound gp gl tiny cost low mn md
  have le : 100 * |(sF : ℝ)| ≤ p := by linarith only [h,Nat.cast_nonneg (α := ℝ) p]
  exact_mod_cast le

end MultiTotal.Group
