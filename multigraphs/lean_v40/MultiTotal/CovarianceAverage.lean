import TotalColoring.Resample

/-! Expectations under the open-neighborhood exchange of the v66 proof. -/

namespace MultiTotal.Covariance

open Finset TotalColoring.Selection
open scoped Classical
noncomputable section

variable {Ω Q A : Type}

def covariance (μ : Law Ω) (f g : Ω → ℝ) :=
  μ.avg (fun x => f x * g x) - μ.avg f * μ.avg g

theorem avg_close (μ : Law Ω) (f g : Ω → ℝ) (bad : Ω → Prop)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (same : ∀ x, ¬bad x → f x = g x) :
    |μ.avg f - μ.avg g| ≤ μ.prob bad := by
  rw [← μ.avg_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [abs_mul, abs_of_nonneg (μ.nonneg x hx)]
  by_cases h : bad x
  · rw [ite_eq_left h]
    apply mul_le_of_le_one_right (μ.nonneg x hx)
    exact abs_le.mpr ⟨by linarith only [(hf x).1, (hg x).2],
      by linarith only [(hf x).2, (hg x).1]⟩
  · simp only [ite_eq_right h, same x h, sub_self, abs_zero, mul_zero, le_refl]

variable [Fintype Q] [DecidableEq Q] [Fintype A] (D : Source Q A) (S : Schedule Q A)

theorem exchange_avg (n : ℕ) (U : Finset Q) (f : Copies Q A → ℝ) :
    D.copies.avg (fun z => f (S.exchange n U z)) = D.copies.avg f := by
  have full (z : Copies Q A) : z ∈ D.copies.outcomes := by
    simp [Source.copies, Law.tensor, Source.law]
  unfold Law.avg
  apply sum_bij' (fun z _ => S.exchange n U z) (fun z _ => S.exchange n U z)
    (fun _ _ => full _) (fun _ _ => full _) (fun _ _ => S.exchange_involutive n U _)
    (fun _ _ => S.exchange_involutive n U _)
  intro z _
  rw [D.exchange_mass]

theorem coupled (n : ℕ) (U : Finset Q) (f g : (Q → A) → ℝ) :
    covariance D.law f g =
      D.copies.avg (fun z => f (S.exchange n U z).1 * g (S.exchange n U z).1) -
      D.copies.avg (fun z => f z.1 * g z.2) := by
  rw [exchange_avg D S n U (fun z => f z.1 * g z.1)]
  simp only [covariance, Source.copies, Law.avg_tensor, Law.avg_const, Law.avg_mul]
  have eq : (fun x => f x * D.law.avg g) = (fun x => D.law.avg g * f x) :=
    funext fun _ => mul_comm _ _
  rw [eq, Law.avg_mul, mul_comm (D.law.avg g)]

end
end MultiTotal.Covariance
