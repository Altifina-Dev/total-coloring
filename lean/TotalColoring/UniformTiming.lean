import TotalColoring.RoundTiming

/-! A single degree threshold makes the trial, mean and covariance
bounds hold for the chosen number of rounds for every palette size in
the allowed interval. -/

namespace TotalColoring.Selection.MenuData

noncomputable section

def timingThreshold (β ε γ : ℝ) : ℕ :=
  ⌈max (lambdaBeta ε γ) (max (1 / (β / 1000000000))
    (lambdaSeven (stepsAfterFirst ε γ + 1) (lambdaBeta ε γ) / (ε * γ / 32)))⌉₊

variable {P V C : Type} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
    [Fintype C] (D : MenuData P V C) {ε γ : ℝ}

theorem uniform_schedule (pos : 0 < D.beta) (small : D.beta ≤ 1) (he : 0 < ε)
    (tiny : ε ≤ 1) (scale : γ = D.beta / 10000000000000)
    (large : (timingThreshold D.beta ε γ : ℝ) ≤ D.degree)
    (pal : (1 - γ / 2) * D.degree ≤ (Fintype.card C : ℝ))
    (colors : (Fintype.card C : ℝ) ≤ D.degree) :
    ∃ T : D.Parameters (stepsAfterFirst ε γ + 1), T.epsilon = ε ∧ T.gamma = γ ∧
      (D.toVacancyData T).SmallSteps ∧
      (∑ i, T.sigma i) * Fintype.card C / D.degree = 1 - T.epsilon / 8 := by
  have hg : 0 < γ := by rw [scale]; positivity
  have le : γ ≤ 1 := by linarith only [small, scale]
  have dp : 0 < D.degree := by linarith only [D.degree_ge]
  have cp : 0 < (Fintype.card C : ℝ) :=
    lt_of_lt_of_le (mul_pos (by linarith only [le]) dp) pal
  unfold timingThreshold at large
  obtain ⟨trial, other⟩ := max_le_iff.mp ((Nat.le_ceil _).trans large)
  obtain ⟨mn, cv⟩ := max_le_iff.mp other
  have low := (mul_le_mul tiny le hg.le zero_le_one).trans_eq (one_mul _)
  refine D.schedule pos small he hg scale low trial ?_ ?_ cp colors ?_ ?_
  · rw [div_le_iff₀ dp, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp mn
  · rw [div_le_iff₀ dp, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp cv
  · rw [horizon, le_div_iff₀ cp]
    linarith only [colors, dp, mul_le_mul_of_nonneg_right tiny dp.le]
  · rw [horizon, div_le_iff₀ cp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left pal (by positivity))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ dp.le
    nlinarith only [he, mul_nonneg hg.le (sub_nonneg.mpr le)]

end
end TotalColoring.Selection.MenuData
