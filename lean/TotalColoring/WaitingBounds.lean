import TotalColoring.WaitingTests

/-! The two sorts of waiting tests give the two degree estimates
required by the late palette argument. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction
open scoped Classical
noncomputable section

variable {Z V C J : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} {h : D.Link G X A j w θ B}
    {T : (D.menu h).Parameters R} {F : D.Zones b} {H : Transfers V C}
    {U : J → Finset (Trial V C n)} {k : J → ℕ}
    {G₀ : SimpleGraph V} {old M : Classes G₀ C} {P₀ : Trial V C n → Prop}
    {weight : ↥A → V → ℝ} {ν : ℝ}
    (after : D.AfterSwitch h T F H (tests C n j X G (constraint G d θ X A)) U k old
      weight θ ν P₀ M)

include after

theorem AfterSwitch.wait_bound (L : SimpleGraph Z) [DecidableRel L.Adj]
    (x : Z) (u : Bool) (eq : (if u then G else constraint G d θ X A) = L) :
    degreeTo L (M.waitingSet X j) x ≤ T.epsilon * d := by
  let Y := X.filter (L.Adj x)
  have same : tests C n j X G (constraint G d θ X A) (u,x) =
      Y.map (j.trans (embed V C (Route V n))) := by
    unfold tests
    congr 1
    ext y
    simp only [mem_filter, Y, eq]
  have bound := after.waiting (u,x) Y (filter_subset _ _) same
  have swap : (M.waitingSet X j).filter (L.Adj x) =
      Y.filter fun y => M.paint (j y) = none := by
    ext y
    simp only [Y, Classes.waitingSet, mem_filter]
    tauto
  rw [degreeTo, swap]
  exact bound.le

theorem AfterSwitch.wait_G (x : Z) :
    degreeTo G (M.waitingSet X j) x ≤ T.epsilon * d :=
  after.wait_bound G x true rfl

theorem AfterSwitch.wait_J (x : Z) :
    degreeTo (constraint G d θ X A) (M.waitingSet X j) x ≤ T.epsilon * d :=
  after.wait_bound _ x false rfl

end
end TotalColoring.Oriented.System
