import TotalColoring.UniformTiming

/-! The minimum number of equal increments after the first step,
as specified in v40. Adapted from RoundTiming and UniformTiming.
The degree threshold can be imposed for every shorter count at once. -/

namespace TotalColoring.Selection.MenuData

open Finset
noncomputable section

def extraSteps (ε γ t : ℝ) : ℕ := ⌈(t - 1/1000) / ((ε * γ)^2 / 10000000)⌉₊

theorem extra_le {ε γ t : ℝ} (last : t ≤ 1 + γ) :
    extraSteps ε γ t ≤ stepsAfterFirst ε γ := by
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right ((sub_le_self t (by norm_num)).trans last) (by positivity)

theorem minimal {ε γ t : ℝ} (he : 0 < ε) (hg : 0 < γ) (start : 1 / 1000 < t) :
    0 < extraSteps ε γ t ∧
    0 ≤ (t - 1/1000) / extraSteps ε γ t ∧
    (t - 1/1000) / extraSteps ε γ t ≤ (ε * γ)^2 / 10000000 ∧
    ∀ k : ℕ, 0 < k → (t - 1/1000) / k ≤ (ε * γ)^2 / 10000000 → extraSteps ε γ t ≤ k := by
  have pos : 0 < (ε * γ)^2 / 10000000 := by positivity
  have rem := sub_pos.mpr start
  have le : (t - 1/1000) / ((ε * γ)^2 / 10000000) ≤ (extraSteps ε γ t : ℝ) := Nat.le_ceil _
  have ge : (0 : ℝ) < extraSteps ε γ t := (div_pos rem pos).trans_le le
  refine ⟨by exact_mod_cast ge, div_nonneg rem.le ge.le, ?_, ?_⟩
  · rw [div_le_iff₀ ge, mul_comm]
    exact (div_le_iff₀ pos).mp le
  intro k hk good
  rw [extraSteps, Nat.ceil_le, div_le_iff₀ pos, mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hk)).mp good

def exactThreshold (β ε γ : ℝ) (m : ℕ) : ℕ :=
  ⌈max (lambdaBeta ε γ) (max (1 / (β / 1000000000))
    (lambdaSeven (m + 1) (lambdaBeta ε γ) / (ε * γ / 32)))⌉₊

variable {P V C : Type} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
    [Fintype C] (D : MenuData P V C) {ε γ : ℝ}

theorem exact_schedule (pos : 0 < D.beta) (small : D.beta ≤ 1) (he : 0 < ε)
    (tiny : ε ≤ 1) (scale : γ = D.beta / 10000000000000)
    (large : ∀ m ≤ stepsAfterFirst ε γ, (exactThreshold D.beta ε γ m : ℝ) ≤ D.degree)
    (pal : (1 - γ / 2) * D.degree ≤ (Fintype.card C : ℝ))
    (colors : (Fintype.card C : ℝ) ≤ D.degree) :
    let t := horizon ε D.degree (Fintype.card C)
    let m := extraSteps ε γ t
    ∃ T : D.Parameters (m + 1), T.epsilon = ε ∧ T.gamma = γ ∧ T.sigma = increment m t ∧
      m ≤ stepsAfterFirst ε γ ∧
      (D.toVacancyData T).SmallSteps ∧
      (∑ i, T.sigma i) * Fintype.card C / D.degree = 1 - T.epsilon / 8 := by
  intro t m
  have hg : 0 < γ := by rw [scale]; positivity
  have le : γ ≤ 1 := by linarith only [small, scale]
  have dp : 0 < D.degree := by linarith only [D.degree_ge]
  have cp : 0 < (Fintype.card C : ℝ) :=
    lt_of_lt_of_le (mul_pos (by linarith only [le]) dp) pal
  have start : 1 / 1000 < t := by
    unfold t
    rw [horizon, lt_div_iff₀ cp]
    linarith only [colors, dp, mul_le_mul_of_nonneg_right tiny dp.le]
  have endtime : t ≤ 1 + γ := by
    unfold t
    rw [horizon, div_le_iff₀ cp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left pal (by positivity))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ dp.le
    nlinarith only [he, mul_nonneg hg.le (sub_nonneg.mpr le)]
  have big := large m (extra_le endtime)
  unfold exactThreshold at big
  obtain ⟨trial, other⟩ := max_le_iff.mp ((Nat.le_ceil _).trans big)
  obtain ⟨mn, cv⟩ := max_le_iff.mp other
  have low := (mul_le_mul tiny le hg.le zero_le_one).trans_eq (one_mul _)
  have mean : 1 / D.degree ≤ D.beta / 1000000000 := by
    rw [div_le_iff₀ dp, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp mn
  have cov : lambdaSeven (m + 1) (lambdaBeta ε γ) / D.degree ≤ ε * γ / 32 := by
    rw [div_le_iff₀ dp, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp cv
  obtain ⟨hm, nn, bound, _⟩ := minimal he hg start
  have exactTime : (∑ i, increment m t i) * Fintype.card C / D.degree = 1 - ε / 8 := by
    have dpos := cp.trans_le colors
    rw [elapsed hm]
    unfold t horizon
    rw [div_mul_cancel₀ _ cp.ne', mul_div_cancel_right₀ _ dpos.ne']
  have inc (i : Fin (m + 1)) : 0 ≤ increment m t i ∧ increment m t i ≤ 1 := by
    unfold increment
    split
    · norm_num
    · have hsq := pow_le_one₀ (mul_pos he hg).le low (n := 2)
      exact ⟨nn, bound.trans (by linarith only [hsq])⟩
  let T : D.Parameters (m + 1) :=
    ⟨ε, γ, increment m t, 0, rfl, rfl, pos, small, he, hg, scale, low,
      trial, mean, cov, colors, inc, (elapsed hm t).trans_le endtime, exactTime.le⟩
  refine ⟨T, rfl, rfl, rfl, extra_le endtime, ?_, exactTime⟩
  intro i hi
  change increment m t i ≤ (ε * γ) ^ 2 / 10000000
  rw [increment, ite_eq_right hi]
  exact bound

end
end TotalColoring.Selection.MenuData
