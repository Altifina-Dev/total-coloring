import TotalColoring.FlowChoose

/-! Numerical input for selecting all paths on an actual host. The
budget on the number of readers is uniform over the palette size. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction Flow
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

variable (T : D.Plan h R)

abbrev Plan.eps {D : System C S n (τ₁ / d) τ} {h : D.Link G X A j w θ B}
    (T : D.Plan h R) : ℝ := T.epsilon

structure PathBudget (γ L ν δ : ℝ) : Prop where
  timed : D.Timed h T
  tp : 0 ≤ τ
  scale : 2 * τ + (selectionError R T.epsilon T.gamma + 1) * τ₁ ≤ T.epsilon / 6
  screen : ScreenBudget n d γ D.t T.epsilon (lambdaBeta T.epsilon T.gamma)
  mean : 2 * (100*w) ≤ ν / 4
  contact : D.ContactReady h T ν
  numbers : RunBudget L θ ν δ T.epsilon T.gamma n R d
  openCost : lambdaBeta T.epsilon T.gamma * D.t ≤ δ/10
  big : 20 * ((n:ℝ)+2)^2 ≤ γ*d

structure PathInputs (γ L ν δ ε g τ₁ τ w θ t : ℝ) (n d R : ℕ) : Prop where
  tp : 0 ≤ τ
  scale : 2 * τ + (selectionError R ε g + 1) * τ₁ ≤ ε / 6
  screen : ScreenBudget n d γ t ε (lambdaBeta ε g)
  mean : 2 * (100*w) ≤ ν / 4
  contact : ∀ {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
      [DecidableEq C] (W : VacancyData P Z C R), W.degree = d → W.epsilon = ε → W.gamma = g →
      ∃ L' δ' E m H, W.TailNumbers τ₁ θ ν (100*w) L' δ' E m H
  numbers : RunBudget L θ ν δ ε g n R d
  openCost : lambdaBeta ε g * t ≤ δ/10
  big : 20 * ((n:ℝ)+2)^2 ≤ γ*d

theorem plan_with_inputs {γ L ν δ ε g : ℝ} (pos : 0 < w ^ 2) (he : 0 < ε) (tiny : ε ≤ 1)
    (scale : g = w ^ 2 / 10000000000000)
    (large : MenuData.timingThreshold (w^2) ε g ≤ d)
    (pal : (1 - g / 2) * d ≤ (Fintype.card C : ℝ))
    (colors : Fintype.card C ≤ d)
    (inp : PathInputs γ L ν δ ε g τ₁ τ w θ D.t n d (MenuData.stepsAfterFirst ε g + 1)) :
    ∃ T : D.Plan h (MenuData.stepsAfterFirst ε g + 1),
      T.eps = ε ∧ D.PathBudget h T γ L ν δ := by
  obtain ⟨T,eq,eg,steps⟩ := D.schedule_plan h pos he tiny scale large pal colors
  refine ⟨T,eq,steps,inp.tp,?_,?_,inp.mean,?_,?_,?_,inp.big⟩
  · rw [eq,eg]
    exact inp.scale
  · rw [eq,eg]
    exact inp.screen
  · exact inp.contact (D.processData h T) rfl eq eg
  · rw [eq,eg]
    exact inp.numbers
  · rw [eq,eg]
    exact inp.openCost

end
end TotalColoring.Oriented.System
