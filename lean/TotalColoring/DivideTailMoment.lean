import TotalColoring.SelectionLawMoment
import TotalColoring.SelectionCovariance

/-! The exponential moment of a weighted sum of independent fair
signs. Only parameters of absolute value at most one are needed.
The cubic Taylor bounds for the two signs cancel their odd terms. -/

namespace TotalColoring.Divide

open Finset Real Selection
noncomputable section

def fair (B : Type) [Fintype B] : Source B Bool where
  atom _ := bitMass (1 / 2)
  nonneg _ b := by cases b <;> norm_num [bitMass]
  total _ := by norm_num [bitMass]

private theorem sign_exp {x : ℝ} (hx : |x| ≤ 1) :
    (exp x + exp (-x)) / 2 ≤ exp (x ^ 2 / 2) := by
  have estimate (y : ℝ) (hy : |y| ≤ 1) :
      exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ≤ y ^ 4 * (5 / 96) := by
    have h := (abs_le.mp (Real.exp_bound hy (by decide : 0 < 4))).2
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ y ^ 4)] at h
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith only [h]
  linarith only [estimate x hx, estimate (-x) (by rwa [abs_neg]),
    Real.quadratic_le_exp_of_nonneg (x := x ^ 2 / 2) (by positivity),
    show 0 ≤ x ^ 4 by positivity]

variable {B : Type} [Fintype B] [DecidableEq B]

theorem fair_moment (U : Finset B) (α : B → ℝ) (hα : ∀ b ∈ U, |α b| ≤ 1)
    (r : ℝ) (hr : |r| ≤ 1) :
    (fair B).law.avg (fun f => exp (r * ∑ b ∈ U, if f b then α b else -α b)) ≤
      exp (U.card * (r ^ 2 / 2)) := by
  let F (i : B) (b : Bool) := exp (r * (if b then α i else -α i))
  have small (i : B) (hi : i ∈ U) :
      ∑ b, bitMass (1 / 2) b * F i b ≤ exp (r ^ 2 / 2) := by
    have size : |r * α i| ≤ |r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (hα i hi)
    have limit := pow_le_pow_left₀ (abs_nonneg _) size 2
    rw [sq_abs, sq_abs] at limit
    calc
      _ = (exp (r * α i) + exp (-(r * α i))) / 2 := by simp [F, bitMass]; ring
      _ ≤ exp ((r * α i) ^ 2 / 2) := sign_exp (size.trans hr)
      _ ≤ _ := exp_le_exp.mpr (div_le_div_of_nonneg_right limit (by norm_num))
  calc
    _ = (fair B).law.avg (fun f => ∏ i ∈ U, F i (f i)) := by
      simp only [mul_sum, Real.exp_sum, F]
    _ = ∏ i ∈ U, ∑ b, bitMass (1 / 2) b * F i b :=
      bernoulli_avg_product (fun _ => 1 / 2) (fun _ => by norm_num) U F
    _ ≤ ∏ _i ∈ U, exp (r ^ 2 / 2) := by
      refine Finset.prod_le_prod₀ ?_ small
      intro i _
      exact sum_nonneg fun b _ => mul_nonneg ((fair B).nonneg i b) (exp_pos _).le
    _ = _ := by rw [prod_const, ← exp_nat_mul]

end
end TotalColoring.Divide
