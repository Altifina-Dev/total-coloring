import TotalColoring.ReturnTimingScale

/-! Section 7. A uniform degree threshold makes the loss from the
transfers at most a quarter, sufficient for the cut estimate. -/

namespace TotalColoring.Host

theorem pair_loss_scale {L γ : ℝ} (lp : 1 ≤ L) (gp : 0 < γ) (n : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, (0 : ℝ) < d ∧ n * (2 * (58 * (L + 2) / (γ * d)) +
      (2 * 85^4 * (d : ℝ)^((1 : ℝ)/3)) * (5 / (γ * d)) + 4 * (5 / (γ * d)) * n) ≤ 1 / 4 := by
  obtain ⟨D, large⟩ := timing_errors lp gp (by norm_num : (0 : ℝ) < 1 / 2) n
  refine ⟨D, ?_⟩
  intro d hd
  obtain ⟨dp, bound⟩ := large d hd
  let p := 5 / (γ * d)
  let c := 2 * (58 * (L + 2) / (γ * d)) + (2 * 85^4 * (d : ℝ)^((1 : ℝ)/3)) * p
  have pos := zero_lt_one.trans_le lp
  have pn : 0 ≤ p := by unfold p; positivity
  have cn : 0 ≤ c := by unfold c; positivity
  change (n + 2 : ℝ) * c + 4 * p * ((n : ℝ) + 2)^2 ≤ _ at bound
  refine ⟨dp, ?_⟩
  change n * (c + 4 * p * n) ≤ (1 : ℝ) / 4
  linarith only [bound, pn, cn, mul_nonneg pn (Nat.cast_nonneg (α := ℝ) n)]

end TotalColoring.Host
