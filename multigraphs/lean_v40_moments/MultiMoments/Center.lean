import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
## Changing the center of a moment

A supporting line for the integer power on the nonnegative half-line
gives both the bound at a mean and the two-term power inequality.
The mean defining the new center may use a different probability law
from the law under which the moment is taken.
-/

namespace MultiTotal.Moments

open MeasureTheory
noncomputable section

private theorem supporting_line (n : ℕ) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a ^ (n + 1) + ((n : ℝ) + 1) * a ^ n * (x - a) ≤ x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := mul_le_mul_of_nonneg_right ih hx
    have slack : 0 ≤ ((n : ℝ) + 1) * a ^ n * (x - a) ^ 2 := by positivity
    simp only [Nat.cast_succ, pow_succ] at step ⊢
    linarith only [step, slack]

private theorem two_terms (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (n + 1) ≤ 2 ^ n * (x ^ (n + 1) + y ^ (n + 1)) := by
  have mid : 0 ≤ (x + y) / 2 := by positivity
  have avg : 2 * ((x + y) / 2) ^ (n + 1) ≤ x ^ (n + 1) + y ^ (n + 1) := by
    linarith only [supporting_line n mid hx, supporting_line n mid hy]
  calc
    _ = 2 ^ n * (2 * ((x + y) / 2) ^ (n + 1)) := by
      rw [← mul_assoc, ← pow_succ, ← mul_pow, show 2 * ((x + y) / 2) = x + y by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left avg (by positivity)

variable {Ω : Type} [MeasurableSpace Ω]

private theorem mean_power (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → ℝ)
    (hn : ∀ x, 0 ≤ h x) (hi : Integrable h μ) (n : ℕ)
    (hp : Integrable (fun x => h x ^ (n + 1)) μ) :
    (∫ x, h x ∂μ) ^ (n + 1) ≤ ∫ x, h x ^ (n + 1) ∂μ := by
  let a := ∫ x, h x ∂μ
  let t := ((n : ℝ) + 1) * a ^ n
  have ha : 0 ≤ a := integral_nonneg hn
  have li : Integrable (fun x => t * (h x - a)) μ :=
    (hi.sub (integrable_const a)).const_mul t
  calc
    _ = ∫ x, a ^ (n + 1) + t * (h x - a) ∂μ := by
      rw [integral_add (integrable_const _) li, integral_const_mul,
        integral_sub hi (integrable_const a)]
      simp [a]
    _ ≤ _ := integral_mono ((integrable_const _).add li) hp
      (fun x => supporting_line n ha (hn x))

private theorem bounded_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (fm : Measurable f) {B : ℝ} (fb : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' fm.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using fb x)

theorem integrable_deviation (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (fm : Measurable f) {B : ℝ} (fb : ∀ x, |f x| ≤ B) (c : ℝ) (m : ℕ) :
    Integrable (fun x => |f x - c| ^ m) μ := by
  have h := ((bounded_integrable μ fm fb).sub (integrable_const c)).abs
  refine (integrable_const ((B + |c|) ^ m)).mono_nonneg
    (h.aestronglyMeasurable.pow m) (ae_of_all _ fun x => pow_nonneg (abs_nonneg _) _) ?_
  refine ae_of_all _ fun x => pow_le_pow_left₀ (abs_nonneg _) ?_ m
  exact (abs_sub _ _).trans (add_le_add (fb x) le_rfl)

private theorem shift_succ (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (fm : Measurable f) {B : ℝ} (fb : ∀ x, |f x| ≤ B) (c : ℝ) (n : ℕ) :
    (∫ x, |f x - (∫ y, f y ∂μ)| ^ (n+1) ∂ν) ≤ 2 ^ n *
      ((∫ x, |f x - c| ^ (n+1) ∂μ) + (∫ x, |f x - c| ^ (n+1) ∂ν)) := by
  let a := ∫ y, f y ∂μ
  have hi : Integrable (fun x => f x - c) μ :=
    (bounded_integrable μ fm fb).sub (integrable_const c)
  have main : |a - c| ^ (n+1) ≤ ∫ x, |f x - c| ^ (n+1) ∂μ := by
    have le : |a - c| ≤ ∫ x, |f x - c| ∂μ := by
      have h := abs_integral_le_integral_abs (μ := μ) (f := fun x => f x - c)
      rw [integral_sub (bounded_integrable μ fm fb) (integrable_const c)] at h
      simpa [a] using h
    exact (pow_le_pow_left₀ (abs_nonneg _) le _).trans
      (mean_power μ (fun x => |f x - c|) (fun _ => abs_nonneg _) hi.abs n
        (integrable_deviation μ fm fb c (n+1)))
  have vi := integrable_deviation ν fm fb c (n+1)
  have point (x : Ω) : |f x - a| ^ (n+1) ≤
      2 ^ n * (|a - c| ^ (n+1) + |f x - c| ^ (n+1)) := by
    have tri : |f x - a| ≤ |a - c| + |f x - c| := by
      rw [abs_sub_comm (f x) a, abs_sub_comm (f x) c]
      exact abs_sub_le a c (f x)
    exact (pow_le_pow_left₀ (abs_nonneg _) tri _).trans
      (two_terms n (abs_nonneg _) (abs_nonneg _))
  calc
    _ ≤ ∫ x, 2 ^ n * (|a - c| ^ (n+1) + |f x - c| ^ (n+1)) ∂ν :=
      integral_mono (integrable_deviation ν fm fb a (n+1))
        (((integrable_const _).add vi).const_mul _) point
    _ = 2 ^ n * (|a - c| ^ (n+1) + ∫ x, |f x - c| ^ (n+1) ∂ν) := by
      rw [integral_const_mul, integral_add (integrable_const _) vi]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add main le_rfl) (by positivity)

theorem shift (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (fm : Measurable f) {B : ℝ} (fb : ∀ x, |f x| ≤ B) (c : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫ x, |f x - (∫ y, f y ∂μ)| ^ (2*k) ∂ν) ≤ 2 ^ (2*k - 1) *
      ((∫ x, |f x - c| ^ (2*k) ∂μ) + (∫ x, |f x - c| ^ (2*k) ∂ν)) := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ 2*k by omega)] using
    shift_succ μ ν f fm fb c (2*k - 1)

end
end MultiTotal.Moments
