import TotalColoring.DivideTailMoment
import TotalColoring.SelectionLocalOpen
import TotalColoring.Resample

/-! Fair signs on short cycles. Use the exponential moment for
one coordinate at a time, keeping the sum of squared contributions.
The largest contribution and their total absolute mass then suffice
for the bound on a block. -/

namespace TotalColoring.Split

open Real Finset Selection
open scoped Classical

variable {B : Type} [Fintype B] [DecidableEq B] (U : Finset B) (a : B → ℝ)

theorem sign_moment (r : ℝ) (le : ∀ b ∈ U, |r * a b| ≤ 1) :
    (Divide.fair B).law.avg (fun f => exp (r * ∑ b ∈ U, if f b then a b else -a b)) ≤
      exp ((∑ b ∈ U, (r * a b) ^ 2) / 2) := by
  let F (b : B) (t : Bool) := exp (r * (if t then a b else -a b))
  have coord (b : B) (hb : b ∈ U) :
      ∑ t, (Divide.fair B).atom b t * F b t ≤ exp ((r * a b) ^ 2 / 2) := by
    have single := (Divide.fair B).product_avg {b} F
    simp only [prod_singleton] at single
    rw [← single]
    simpa only [F, sum_singleton, card_singleton, Nat.cast_one, one_mul, mul_ite, mul_neg,
      mul_one] using Divide.fair_moment {b} (fun _ => 1) (by simp) (r * a b) (le b hb)
  calc
    _ = (Divide.fair B).law.avg (fun f => ∏ b ∈ U, F b (f b)) := by
      simp only [mul_sum, Real.exp_sum, F]
    _ = ∏ b ∈ U, ∑ t, (Divide.fair B).atom b t * F b t := (Divide.fair B).product_avg U F
    _ ≤ ∏ b ∈ U, exp ((r * a b) ^ 2 / 2) := Finset.prod_le_prod₀
      (fun b _ => sum_nonneg fun t _ => mul_nonneg ((Divide.fair B).nonneg b t)
        (exp_pos _).le) coord
    _ = _ := by simp only [← Real.exp_sum, div_eq_mul_inv, sum_mul]

theorem sign_tail (r : ℝ) (hr : 0 ≤ r) (le : ∀ b ∈ U, |r * a b| ≤ 1) (z : ℝ) :
    (Divide.fair B).law.prob (fun f => z < |∑ b ∈ U, if f b then a b else -a b|) ≤
      2 * exp ((∑ b ∈ U, (r * a b) ^ 2) / 2 - r * z) := by
  let X (f : B → Bool) := ∑ b ∈ U, if f b then a b else -a b
  have upper := sign_moment U a r le
  have lower := sign_moment U a (-r) (fun b hb => by rw [neg_mul, abs_neg]; exact le b hb)
  simp only [neg_mul, neg_sq] at lower
  have point (f : B → Bool) : (if z < |X f| then exp (r * z) else 0) ≤
      exp (r * X f) + exp (-(r * X f)) := by
    split
    · rename_i h
      refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hr)).trans ?_
      rcases le_total 0 (X f) with hx | hx
      · rw [abs_of_nonneg hx]
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_nonpos hx, mul_neg]
        exact le_add_of_nonneg_left (exp_pos _).le
    · positivity
  have bound := (Divide.fair B).law.avg_le point
  rw [Law.avg_add] at bound
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _), two_mul]
  refine le_trans (le_of_eq ?_) (bound.trans (add_le_add upper lower))
  simp only [Law.prob, Law.avg, sum_mul, ite_mul, mul_ite, mul_zero, zero_mul, X]

theorem block_tail {L s t : ℝ} (one : 1 ≤ s) (hL : 0 < L)
    (small : ∀ b ∈ U, |a b| ≤ L) (mass : ∑ b ∈ U, |a b| ≤ s ^ 4 * t) :
    (Divide.fair B).law.prob (fun f => s ^ 3 * t < |∑ b ∈ U, if f b then a b else -a b|) ≤
      2 * exp (-(s ^ 2 / (2 * L) * t)) := by
  have pos := zero_lt_one.trans_le one
  let r := 1 / (L * s)
  have hr : 0 < r := by unfold r; positivity
  have le (b : B) (hb : b ∈ U) : |r * a b| ≤ 1 := by
    rw [abs_mul, abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left (small b hb) hr.le).trans ?_
    unfold r
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul, one_mul]
    exact le_mul_of_one_le_right hL.le one
  have variance : ∑ b ∈ U, (r * a b) ^ 2 ≤ r ^ 2 * L * (s ^ 4 * t) := by
    calc
      _ ≤ ∑ b ∈ U, r ^ 2 * L * |a b| := by
        apply sum_le_sum
        intro b hb
        rw [mul_pow, ← sq_abs (a b), sq |a b|, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (small b hb) (abs_nonneg _)) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left mass (by positivity)
  refine (sign_tail U a r hr.le le (s ^ 3 * t)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  refine (sub_le_sub (div_le_div_of_nonneg_right variance (by norm_num : (0 : ℝ) ≤ 2))
    le_rfl).trans_eq ?_
  unfold r
  field_simp
  ring

end TotalColoring.Split
