import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import TotalColoring.SelectionProbabilityRate
import TotalColoring.SelectionMenu

/-! A choice of the number of rounds independent of the graph and its
degree. Use slightly more rounds if necessary to have the same finite
index for all palette sizes in the allowed range. -/

namespace TotalColoring.Selection.MenuData

open Finset
noncomputable section

def stepsAfterFirst (ε γ : ℝ) : ℕ := ⌈(1 + γ) / ((ε * γ) ^ 2 / 10000000)⌉₊

def horizon (ε d r : ℝ) := (1 - ε / 8) * d / r

def increment (m : ℕ) (u : ℝ) (i : Fin (m + 1)) :=
  if i.val = 0 then (1 : ℝ) / 1000 else (u - 1 / 1000) / m

theorem elapsed {m : ℕ} (hm : 0 < m) (t : ℝ) : ∑ i, increment m t i = t := by
  rw [Fin.sum_univ_succ]
  simp only [increment, Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero,
    ite_false, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [mul_div_cancel₀ _ pos.ne']
  ring

theorem step_bound {ε γ t : ℝ} (he : 0 < ε) (hg : 0 < γ) (start : 1 / 1000 ≤ t)
    (last : t ≤ 1 + γ) :
    0 < stepsAfterFirst ε γ ∧
    0 ≤ (t - 1 / 1000) / stepsAfterFirst ε γ ∧
    (t - 1 / 1000) / stepsAfterFirst ε γ ≤ (ε * γ) ^ 2 / 10000000 := by
  have pos : (0 : ℝ) < (ε * γ) ^ 2 / 10000000 := by positivity
  have le : (1 + γ) / ((ε * γ) ^ 2 / 10000000) ≤ (stepsAfterFirst ε γ : ℝ) :=
    Nat.le_ceil _
  have ge : (0 : ℝ) < stepsAfterFirst ε γ := lt_of_lt_of_le (by positivity) le
  refine ⟨by exact_mod_cast ge, div_nonneg (sub_nonneg.mpr start) ge.le, ?_⟩
  rw [div_le_iff₀ ge, mul_comm]
  exact (sub_le_self t (by norm_num)).trans (last.trans ((div_le_iff₀ pos).mp le))

variable {P V C : Type} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
    [Fintype C] (D : MenuData P V C) {ε γ : ℝ}

theorem schedule (pos : 0 < D.beta) (small : D.beta ≤ 1) (he : 0 < ε) (hg : 0 < γ)
    (scale : γ = D.beta / 10000000000000) (low : ε * γ ≤ 1)
    (trial : lambdaBeta ε γ ≤ D.degree)
    (mean : 1 / D.degree ≤ D.beta / 1000000000)
    (cov : lambdaSeven (stepsAfterFirst ε γ + 1) (lambdaBeta ε γ) / D.degree ≤ ε * γ / 32)
    (count : 0 < (Fintype.card C : ℝ)) (colors : (Fintype.card C : ℝ) ≤ D.degree)
    (start : 1 / 1000 ≤ horizon ε D.degree (Fintype.card C))
    (endtime : horizon ε D.degree (Fintype.card C) ≤ 1 + γ) :
    ∃ T : D.Parameters (stepsAfterFirst ε γ + 1), T.epsilon = ε ∧ T.gamma = γ ∧
      (D.toVacancyData T).SmallSteps ∧
      (∑ i, T.sigma i) * Fintype.card C / D.degree = 1 - T.epsilon / 8 := by
  let m := stepsAfterFirst ε γ
  let t := horizon ε D.degree (Fintype.card C)
  obtain ⟨hm, nn, bound⟩ := step_bound he hg start endtime
  have exactTime : (∑ i, increment m t i) * Fintype.card C / D.degree = 1 - ε / 8 := by
    have dpos := count.trans_le colors
    rw [elapsed hm]
    unfold t horizon
    rw [div_mul_cancel₀ _ count.ne', mul_div_cancel_right₀ _ dpos.ne']
  have inc (i : Fin (m + 1)) : 0 ≤ increment m t i ∧ increment m t i ≤ 1 := by
    unfold increment
    split
    · norm_num
    · have hsq := pow_le_one₀ (mul_pos he hg).le low (n := 2)
      exact ⟨nn, bound.trans (by linarith only [hsq])⟩
  let T : D.Parameters (m + 1) :=
    ⟨ε, γ, increment m t, 0, rfl, rfl, pos, small, he, hg, scale, low,
      trial, mean, cov, colors, inc, (elapsed hm t).trans_le endtime, exactTime.le⟩
  refine ⟨T, rfl, rfl, ?_, exactTime⟩
  intro i hi
  change increment m t i ≤ (ε * γ) ^ 2 / 10000000
  rw [increment, ite_eq_right hi]
  exact bound

end
end TotalColoring.Selection.MenuData
