import TotalColoring.SelectionLocalOpen
import TotalColoring.Resample

/-! A two-sided sampling bound for the odd host. Each independent
coordinate contributes a centered real number of absolute value at
most one. The coordinates may have different distributions. -/

namespace TotalColoring.EvenHost

open Selection Finset Real
open scoped Classical

private theorem exp_linear {x : ℝ} (hx : |x| ≤ 1) : exp x ≤ 1 + x + x ^ 2 := by
  have bound := (abs_le.mp (Real.exp_bound hx (by decide : 0 < 2))).2
  rw [sq_abs] at bound
  norm_num [sum_range_succ, Nat.factorial] at bound
  linarith only [bound, sq_nonneg x]

variable {B A : Type} [Fintype B] [DecidableEq B] [Fintype A]
    (D : Source B A) (U : Finset B) (a : B → A → ℝ)
    (nn : ∀ b ∈ U, ∀ t, |a b t| ≤ 1)
    (center : ∀ b ∈ U, (∑ t, D.atom b t * a b t) = 0)

include nn center

theorem sample_moment (r : ℝ) (hr : |r| ≤ 1) :
    D.law.avg (fun f => exp (r * ∑ b ∈ U, a b (f b))) ≤ exp (U.card * r ^ 2) := by
  let F (b : B) (t : A) := exp (r * a b t)
  have coord (b : B) (hb : b ∈ U) :
      ∑ t, D.atom b t * F b t ≤ exp (r ^ 2) := by
    calc
      _ ≤ ∑ t, (D.atom b t * (r ^ 2 + 1) + r * (D.atom b t * a b t)) := by
        apply sum_le_sum
        intro t _
        have size : |r * a b t| ≤ |r| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (nn b hb t)
        have square := pow_le_pow_left₀ (abs_nonneg _) size 2
        rw [sq_abs, sq_abs] at square
        have upper : F b t ≤ 1 + r * a b t + r ^ 2 :=
          (exp_linear (size.trans hr)).trans (add_le_add_right square _)
        exact (mul_le_mul_of_nonneg_left upper (D.nonneg b t)).trans_eq (by ring)
      _ = r ^ 2 + 1 := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, D.total, center b hb]
        ring
      _ ≤ _ := Real.add_one_le_exp _
  calc
    _ = D.law.avg (fun f => ∏ b ∈ U, F b (f b)) := by
      simp only [mul_sum, Real.exp_sum, F]
    _ = ∏ b ∈ U, ∑ t, D.atom b t * F b t := D.product_avg U F
    _ ≤ ∏ _b ∈ U, exp (r ^ 2) := Finset.prod_le_prod₀
      (fun b _ => sum_nonneg fun t _ => mul_nonneg (D.nonneg b t) (exp_pos _).le) coord
    _ = _ := by rw [prod_const, ← exp_nat_mul]

theorem sample_tail (r : ℝ) (hr : 0 ≤ r) (le : r ≤ 1) (z : ℝ) :
    D.law.prob (fun f => z < |∑ b ∈ U, a b (f b)|) ≤
      2 * exp ((U.card : ℝ) * r ^ 2 - r * z) := by
  let X (f : B → A) := ∑ b ∈ U, a b (f b)
  have upper := sample_moment D U a nn center r (by rwa [abs_of_nonneg hr])
  have lower := sample_moment D U a nn center (-r) (by rwa [abs_neg, abs_of_nonneg hr])
  rw [neg_sq] at lower
  have point (f : B → A) : (if z < |X f| then exp (r * z) else 0) ≤
      exp (r * X f) + exp (-r * X f) := by
    split
    · rename_i h
      refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hr)).trans ?_
      rcases le_total 0 (X f) with hx | hx
      · rw [abs_of_nonneg hx]
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_nonpos hx, mul_neg, neg_mul]
        exact le_add_of_nonneg_left (exp_pos _).le
    · positivity
  have bound := D.law.avg_le point
  rw [Law.avg_add] at bound
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _), two_mul]
  refine le_trans (le_of_eq ?_) (bound.trans (add_le_add upper lower))
  simp only [Law.prob, Law.avg, sum_mul, ite_mul, mul_ite, mul_zero, zero_mul, X]

end TotalColoring.EvenHost
