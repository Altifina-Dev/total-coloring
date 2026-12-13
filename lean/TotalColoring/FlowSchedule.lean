import TotalColoring.FlowPlan
import TotalColoring.UniformTiming
import TotalColoring.ScreenOutcome

/-! The selection schedule uses one set of round sizes for all test
families. The threshold is chosen before the host and its order. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

structure Timed (T : D.Plan h R) : Prop where
  steps : (D.processData h T).SmallSteps
  endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8

theorem schedule_plan {ε γ : ℝ} (pos : 0 < w ^ 2) (he : 0 < ε) (tiny : ε ≤ 1)
    (scale : γ = w ^ 2 / 10000000000000)
    (large : MenuData.timingThreshold (w^2) ε γ ≤ d)
    (pal : (1 - γ / 2) * d ≤ (Fintype.card C : ℝ))
    (colors : Fintype.card C ≤ d) :
    ∃ T : D.Plan h (MenuData.stepsAfterFirst ε γ + 1), T.epsilon = ε ∧ T.gamma = γ ∧
      D.Timed h T := by
  obtain ⟨T,eq,eg,steps,last⟩ := (D.menu h).uniform_schedule pos h.small he tiny scale
    (Nat.cast_le.mpr large) pal (Nat.cast_le.mpr colors)
  exact ⟨T,eq,eg,steps,last⟩

variable (T : D.Plan h R)

theorem Plan.sigma_nn : 0 ≤ ∑ j, T.sigma j :=
  sum_nonneg fun i _ => (T.inc i).1

theorem Plan.sigma_bound : ∑ j, T.sigma j ≤ 2 := by
  refine T.horizon.trans ?_
  linarith only [T.gamma_eq,T.beta_le]

theorem Plan.rate : (∑ j, T.sigma j) * Fintype.card C / d ≤ 1 :=
  T.budget.trans (sub_le_self _ (div_nonneg T.epsilon_pos.le (by norm_num)))

end
end TotalColoring.Oriented.System
