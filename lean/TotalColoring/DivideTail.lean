import TotalColoring.DivideTailMoment

/-! The two tails of a dyadic test in the division lemma.
The exponential parameter 1/s gives the desired bound directly,
even for an empty test. -/

namespace TotalColoring.Divide

open Finset Real Selection
noncomputable section

private theorem abs_tail {Ω : Type} (μ : Law Ω) (X : Ω → ℝ) (a r w : ℝ)
    (hr : 0 ≤ r) (hu : μ.avg (fun x => exp (r * X x)) ≤ exp w)
    (hl : μ.avg (fun x => exp (-r * X x)) ≤ exp w) :
    μ.prob (fun x => a < |X x|) ≤ 2 * exp (w - r * a) := by
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _), two_mul]
  refine le_trans ?_ (add_le_add hu hl)
  unfold Law.prob Law.avg
  rw [sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have nn := μ.nonneg x hx
  dsimp only
  rw [← mul_add]
  split
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ nn
    rcases le_total 0 (X x) with hX | hX
    · rw [abs_of_nonneg hX] at h
      exact le_add_of_le_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hr))
        (exp_pos _).le
    · rw [abs_of_nonpos hX] at h
      rw [neg_mul, ← mul_neg]
      exact le_add_of_nonneg_of_le (exp_pos _).le
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hr))
  · rw [zero_mul]
    positivity

variable {B : Type} [Fintype B] [DecidableEq B]

theorem fair_tail (U : Finset B) (α : B → ℝ) (j : ℕ) {s t : ℝ}
    (hs : 85 ≤ s) (hU : (U.card : ℝ) ≤ t) (hα : ∀ b ∈ U, |α b| ≤ 1) :
    (fair B).law.prob (fun f =>
      t / s + s ^ 3 * (j + 1 : ℝ) < |∑ b ∈ U, if f b then α b else -α b|) ≤
      2 * exp (-t / (2 * s ^ 2) - s ^ 2 * (j + 1 : ℝ)) := by
  have pos : 0 < s := by linarith only [hs]
  have hr : |1 / s| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ pos]
    linarith only [hs]
  have upper := fair_moment U α hα (1 / s) hr
  have lower := fair_moment U α hα (-(1 / s)) (by rwa [abs_neg])
  rw [neg_sq] at lower
  refine (abs_tail (fair B).law (fun f => ∑ b ∈ U, if f b then α b else -α b)
    (t / s + s ^ 3 * (j + 1 : ℝ)) (1 / s) _ (by positivity) upper lower).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  refine (sub_le_sub (mul_le_mul_of_nonneg_right hU (by positivity)) le_rfl).trans_eq ?_
  field_simp
  ring

end
end TotalColoring.Divide
