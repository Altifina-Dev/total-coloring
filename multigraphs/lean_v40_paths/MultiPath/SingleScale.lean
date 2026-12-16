import MultiCut.Threshold
import MultiTotalNext.RoundStageAllowance
import TotalColoring.RestoreScalePowers

/-! Choose the rate before the degree. The logarithmic protection
fee and the allowance then fit the two bounds for exceptional classes. -/

namespace MultiTotal.Stage

open Filter

theorem single_scale {γ ε η κ : ℝ} (gp : 0 < γ) (ep : 0 < ε) (kp : 0 < κ)
    (low : 240 * η ≤ ε * γ) (classSize : 720 * η ≤ ε * κ) :
    ∀ᶠ d : ℕ in atTop, ∀ u : ℝ, γ*d/5 ≤ u →
      12*η*d + 2*(Real.log d)^2 ≤ ε*u/2 ∧
      9 * (4 * η * d / ε) + allowance d ≤ κ*d/10 := by
  let c := max 2 (max (40 / (ε * γ)) (20 / κ))
  obtain ⟨D, big⟩ := TotalColoring.Restore.scale_powers c (le_max_left _ _)
  filter_upwards [eventually_ge_atTop D] with d hd
  intro u hu
  obtain ⟨dp, one, _, _, budget, logs⟩ := big d hd
  have bound (a : ℝ) (ha : a ≤ c) : a * allowance d ≤ d :=
    (mul_le_mul_of_nonneg_right ha (by unfold allowance; positivity)).trans budget
  have first := bound _ (le_max_of_le_right (le_max_left _ _))
  have second := bound _ (le_max_of_le_right (le_max_right _ _))
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos ep gp)] at first
  rw [div_mul_eq_mul_div, div_le_iff₀ kp] at second
  have lg : (Real.log d)^2 ≤ allowance d := by
    have pow : (Real.log d)^2 ≤ (Real.log d)^6 + 1 := by
      by_cases h : (Real.log d)^2 ≤ 1
      · exact h.trans (le_add_of_nonneg_left (by positivity))
      have h' := le_self_pow₀ (le_of_not_ge h) (by decide : (3:ℕ) ≠ 0)
      rw [← pow_mul] at h'
      exact h'.trans (le_add_of_nonneg_right zero_le_one)
    have paid := mul_le_mul_of_nonneg_left one
      (by positivity : 0 ≤ (3 * (Real.log d)^6 + 1) * 23)
    unfold allowance
    linarith only [paid, logs, pow, show 0 ≤ (Real.log d)^6 by positivity]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right low dp.le,
      mul_le_mul_of_nonneg_left hu ep.le, first, lg]
  · have cl : 9 * (4 * η * d / ε) ≤ κ * d / 20 := by
      rw [← mul_div_assoc, div_le_iff₀ ep]
      linarith only [mul_le_mul_of_nonneg_right classSize dp.le]
    linarith only [cl, second]

theorem single_threshold (N : ℕ) {γ ε κ : ℝ} (gp : 0 < γ) (ep : 0 < ε) (kp : 0 < κ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 240 * (3 * Graph.Selection.rate N n) ≤ ε * γ ∧
      720 * (3 * Graph.Selection.rate N n) ≤ ε * κ := by
  obtain ⟨n₁, h₁⟩ := Graph.route_threshold N (by positivity : 0 < ε * γ * 3 / 10)
  obtain ⟨n₂, h₂⟩ := Graph.route_threshold N (by positivity : 0 < ε * κ / 10)
  refine ⟨max n₁ n₂, ?_⟩
  intro n hn
  obtain ⟨a,b⟩ := max_le_iff.mp hn
  constructor
  · linarith only [(h₁ n a).1]
  · linarith only [(h₂ n b).1]

end MultiTotal.Stage
