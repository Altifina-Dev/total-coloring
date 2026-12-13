import TotalColoring.LocalLoss
import TotalColoring.RouteSelection

/-! A single outcome for the path process with the two random
deletion rules. Transfer and light-contact restrictions require
additional deletion rules and their own estimates. -/

namespace TotalColoring.Oriented.System

open Finset Selection
noncomputable section

variable {Z V C I J : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R) (F : D.Zones b) (Y : I → Finset (Site V C n))

abbrev processData := (D.menu h).toVacancyData T

def cost :=
  let v := (D.processData h T).budgetConstant / d
  v * Fintype.card C * (v * (D.interaction + b))

theorem at_vertex {err small core : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * τ + ((D.processData h T).badFactor + 1) * τ₁ + core ≤ T.epsilon / 6)
    (fine : err + small ≤ T.epsilon / 50) (pos : 0 ≤ D.interaction + b)
    (enough : D.cost h T (b := b) ≤ τ + 3 * core / 10 + small + T.epsilon / 50)
    (miss : ∀ i, ∀ v ∈ Y i, (∑ j, T.sigma j) * ((D.menu h).missedAt v).card / d ≤ err) :
    (D.menu h).VertexLoss T (F.kept (D.processData h T)) Y err small core := by
  let M := D.menu h
  let W := D.processData h T
  refine ⟨nonneg, scale, fine, miss, ?_⟩
  intro table calibrated i v _
  have bound : ∑ p ∈ M.graph.incident v, M.full p ≤ (Fintype.card C : ℝ) := by
    simpa only [mul_one] using M.graph.incident_mass M.full M.nonneg M.upper v
  exact (F.calibrated_loss W table calibrated (fun q => (M.weight_bound q).2)
    (M.graph.incident v) pos bound).trans enough

variable [Fintype I] [Fintype J] (U : J → Finset (Trial V C n)) (k : J → ℕ)

open scoped Classical in
theorem screened_run (steps : (D.processData h T).SmallSteps) (htau : 0 ≤ τ)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    {err small core : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * τ + ((D.processData h T).badFactor + 1) * τ₁ + core ≤ T.epsilon / 6)
    (fine : err + small ≤ T.epsilon / 50) (pos : 0 ≤ D.interaction + b)
    (enough : D.cost h T (b := b) ≤ τ + 3 * core / 10 + small + T.epsilon / 50)
    (miss : ∀ i, ∀ v ∈ Y i, (∑ j, T.sigma j) * ((D.menu h).missedAt v).card / d ≤ err)
    {a r q : ℕ} (counts : (D.processData h T).Counts F.inspect Y U a r q)
    (sets : ∀ i, Y i ⊆ (D.menu h).real ∧ ((Y i).card : ℝ) ≤ d)
    (moment : ∀ table, (D.processData h T).process.recipe.calibrated table →
      (D.processData h T).MomentBudget table (F.kept (D.processData h T)) Y
        (localRisk (dependencyLimit a r q R)))
    (load : (D.processData h T).OpenBudget U k (localRisk (dependencyLimit a r q R))) :
    let W := D.processData h T
    ∃ table, W.process.recipe.calibrated table ∧
      ∃ x, W.GoodRun table (F.kept W) Y U k x ∧
        ∀ c y, ((testsAt n c (endsIn (F.core y))).filter
          (fun p => F.kept W p x)).card ≤ F.k y := by
  let W := D.processData h T
  have loss := D.at_vertex h T F Y nonneg scale fine pos enough miss
  obtain ⟨table, cal, x, good⟩ :=
    (D.menu h).exists_good_run T (F.kept W) F.inspect Y U k steps D.distinct htau
      endtime (F.retained W) (fun p _ => F.reads W p) counts sets loss moment load
  exact ⟨table, cal, x, good, F.capacity W.schedule R x⟩

end
end TotalColoring.Oriented.System
