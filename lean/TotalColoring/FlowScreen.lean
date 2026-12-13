import TotalColoring.FlowSchedule
import TotalColoring.FlowScreenScale
import TotalColoring.FlowWaiting
import TotalColoring.WaitingTests

/-! Charges on the two waiting tests. Endpoints chosen in the
transfer stage will be excluded from this test before selection. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction Flow
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

variable (T : D.Plan h R)

def selectionError (R : ℕ) (ε γ : ℝ) :=
  9216 * lambdaSeven R (lambdaBeta ε γ) / (ε * γ)^2

structure Screened (b : ℝ) : Prop where
  scale : 2 * τ + ((D.processData h T).badFactor + 1) * τ₁ + 0 ≤ T.epsilon / 6
  pos : 0 ≤ D.interaction + b
  enough : D.cost h T (b := b) +
    (∑ i, T.sigma i) / d * (Fintype.card C * τ + T.epsilon / 400 * d) ≤
      τ + 3 * 0 / 10 + T.epsilon / 100
  miss : ∀ i, ∀ v ∈ tests C n j X G (constraint G d θ X A) i,
    (∑ j, T.sigma j) * ((D.menu h).missedAt v).card / d ≤ T.epsilon / 100

theorem screen {γ : ℝ} (tp : 0 ≤ τ) (rd : Fintype.card C ≤ d) (edge : D.p = 5/(γ*d))
    (scale : 2 * τ + (selectionError R T.epsilon T.gamma + 1) * τ₁ ≤ T.epsilon / 6)
    (budget : ScreenBudget n d γ D.t T.epsilon (lambdaBeta T.epsilon T.gamma))
    (pos : 0 ≤ D.interaction + 3*D.t*d)
    (absent : ∀ x ∈ S, ((D.absent x).card : ℝ) ≤ Restore.allowance d) :
    D.Screened h T (3*D.t*d) := by
  refine ⟨?_,pos,?_,?_⟩
  · rw [add_zero]
    exact scale
  · have top : D.interaction ≤ meetBound n γ := by
      rw [interaction,edge]
      exact budget.encounters rd
    exact budget.pay (Plan.sigma_nn D h T) (Plan.sigma_bound D h T) tp T.epsilon_pos
      (Plan.rate D h T) rd (D.processData h T).budget_nn pos top
  intro i y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ((h.test_size i).1 hy)
  rw [show (D.menu h).missedAt (embed V C (Oriented.Route V n) x) =
    D.absent x from D.missing h x hx]
  exact budget.few (Plan.sigma_nn D h T) (Plan.sigma_bound D h T) (absent x hx)

end
end TotalColoring.Oriented.System
