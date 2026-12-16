import MultiSelected.Run
import MultiHolder.VacancyHost
import TotalColoring.FlowScreen

/-! Screening estimates for every real site of the multigraph menu.
We use the v66 encounter estimate with the density rescaled by a
factor of twenty to account for the entry bound of the named paths. -/

namespace TotalColoring.Oriented.System

open Finset Selection Flow
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)

variable (T : (D.multiMenu h).Parameters R)

theorem multi_sigma_nn : 0 ≤ ∑ j, T.sigma j :=
  sum_nonneg fun i _ => (T.inc i).1

theorem multi_sigma_bound : ∑ j, T.sigma j ≤ 2 := by
  refine T.horizon.trans ?_
  linarith only [T.gamma_eq,T.beta_le]

theorem multi_rate : (∑ j, T.sigma j) * Fintype.card C / d ≤ 1 :=
  T.budget.trans (sub_le_self _ (div_nonneg T.epsilon_pos.le (by norm_num)))

structure MultiScreened (b : ℝ) : Prop where
  scale : 2 * τ + ((D.multiProcess h T).badFactor + 1) * τ₁ + 0 ≤ T.epsilon / 6
  pos : 0 ≤ D.interaction + b
  enough : D.multi_cost h T (b := b) +
    (∑ i, T.sigma i) / d * (Fintype.card C * τ + T.epsilon / 400 * d) ≤
      τ + 3 * 0 / 10 + T.epsilon / 100
  miss : ∀ v ∈ (D.multiMenu h).real,
    (∑ j, T.sigma j) * ((D.multiMenu h).missedAt v).card / d ≤ T.epsilon / 100

theorem multi_screen {γ : ℝ} (tp : 0 ≤ τ) (rd : Fintype.card C ≤ d) (edge : D.p = 5/(γ*d))
    (scale : 2 * τ + (selectionError R T.epsilon T.gamma + 1) * τ₁ ≤ T.epsilon / 6)
    (budget : ScreenBudget n d γ D.t T.epsilon (lambdaBeta T.epsilon T.gamma))
    (pos : 0 ≤ D.interaction + 3*D.t*d)
    (absent : ∀ x ∈ S, ((D.absent x).card : ℝ) ≤ MultiTotal.Stage.allowance d) :
    D.MultiScreened h T (3*D.t*d) := by
  refine ⟨?_,pos,?_,?_⟩
  · rw [add_zero]
    exact scale
  · have top : D.interaction ≤ meetBound n γ := by
      rw [interaction,edge]
      exact budget.encounters rd
    exact budget.pay (D.multi_sigma_nn h T) (D.multi_sigma_bound h T) tp T.epsilon_pos
      (D.multi_rate h T) rd (D.multiProcess h T).budget_nn pos top
  intro y hy
  change y ∈ S.map (embed V C (Oriented.Route V n)) at hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  rw [show (D.multiMenu h).missedAt (embed V C (Oriented.Route V n) x) =
    D.absent x from D.multiMissing h x hx]
  exact budget.few (D.multi_sigma_nn h T) (D.multi_sigma_bound h T) (absent x hx)

theorem multi_screen_actual {γ : ℝ} (tp : 0 ≤ τ) (rd : Fintype.card C ≤ d) (edge : D.p = 100/(γ*d))
    (scale : 2 * τ + (selectionError R T.epsilon T.gamma + 1) * τ₁ ≤ T.epsilon / 6)
    (budget : ScreenBudget n d (γ/20) D.t T.epsilon (lambdaBeta T.epsilon T.gamma))
    (pos : 0 ≤ D.interaction + 3*D.t*d)
    (absent : ∀ x ∈ S, ((D.absent x).card : ℝ) ≤ MultiTotal.Stage.allowance d) :
    D.MultiScreened h T (3*D.t*d) := by
  refine D.multi_screen h T tp rd ?_ scale budget pos absent
  rw [edge, div_mul_eq_mul_div, div_div_eq_mul_div]
  norm_num

end
end TotalColoring.Oriented.System
