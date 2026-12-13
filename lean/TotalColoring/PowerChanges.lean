import TotalColoring.Resample
import Mathlib.Algebra.Order.Ring.Abs

/-! A power change inequality and two elementary bounds for the even
moment recurrence. Splitting at twice the resampling cost avoids
fractional exponents in the final constants. -/

namespace TotalColoring.Selection
open Finset
noncomputable section

theorem power_change (x y : ℝ) (k : ℕ) :
    (x ^ (k + 1) - y ^ (k + 1)) ^ 2 ≤
      ((k : ℝ) + 1) ^ 2 * (x - y) ^ 2 * (x ^ (2 * k) + y ^ (2 * k)) := by
  have cmp : |x ^ (k + 1) - y ^ (k + 1)| ≤
      |x - y| * (↑(k + 1 : ℕ) : ℝ) * max |x| |y| ^ (k + 1 - 1) := abs_pow_sub_pow_le ..
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at cmp
  have cap := pow_le_pow_left₀ (abs_nonneg _) cmp 2
  rw [sq_abs, mul_pow, mul_pow, sq_abs, ← pow_mul, Nat.mul_comm k 2] at cap
  refine cap.trans ?_
  rw [mul_comm ((x - y) ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have even := even_two_mul k
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h, even.pow_abs]
    exact le_add_of_nonneg_left (even.pow_nonneg _)
  · rw [max_eq_left h, even.pow_abs]
    exact le_add_of_nonneg_right (even.pow_nonneg _)

theorem power_split (x a : ℝ) (k : ℕ) (nn : 0 ≤ a) :
    a * x ^ (2 * k) ≤ x ^ (2 * (k + 1)) + a ^ (k + 1) := by
  rw [pow_mul, pow_mul, pow_succ, pow_succ]
  rcases le_total a (x ^ 2) with le | le
  · rw [mul_comm a]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left le (pow_nonneg (sq_nonneg x) k))
      (mul_nonneg (pow_nonneg nn k) nn)
  · rw [mul_comm a]
    exact le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg (sq_nonneg x) k) (sq_nonneg x))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) le _) nn)

namespace Law

variable {Ω : Type} (μ : Law Ω)

theorem avg_nonneg {f : Ω → ℝ} (nn : ∀ x, 0 ≤ f x) : 0 ≤ μ.avg f :=
  (μ.avg_const 0).symm.trans_le (μ.avg_le nn)

theorem square_mean (f g : Ω → ℝ) :
    μ.avg (fun x => f x * g x) ^ 2 ≤
      μ.avg (fun x => f x ^ 2) * μ.avg (fun x => g x ^ 2) := by
  let a := μ.avg (fun x => f x ^ 2)
  let b := μ.avg (fun x => g x ^ 2)
  let c := μ.avg (fun x => f x * g x)
  have point (x y : Ω) : 2 * (f x * g x) * (f y * g y) ≤
      f x ^ 2 * g y ^ 2 + g x ^ 2 * f y ^ 2 := by
    linarith only [sq_nonneg (f x * g y - g x * f y)]
  have row (x : Ω) : (2 * c) * (f x * g x) ≤ b * f x ^ 2 + a * g x ^ 2 := by
    have le := μ.avg_le (point x)
    rw [avg_mul, avg_add, avg_mul, avg_mul] at le
    unfold a b c
    linarith only [le]
  have total := μ.avg_le row
  rw [avg_mul, avg_add, avg_mul, avg_mul] at total
  unfold a b c at total
  linarith only [total]

end Law
end
end TotalColoring.Selection
