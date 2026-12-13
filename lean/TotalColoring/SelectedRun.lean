import TotalColoring.MaskMoments
import TotalColoring.SelectionLocalMaskCounts

/-! Obtain one run meeting all the test-set and load bounds for the
two random deletion rules. Inputs are explicit counts, numerical
inequalities and the hypotheses of the stopped-walk construction. -/

namespace TotalColoring.Oriented.System

open Finset Selection
noncomputable section

variable {Z V C I J : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R) (F : D.Zones b) (Y : I → Finset (Site V C n))

variable [Fintype I] [Fintype J] (U : J → Finset (Trial V C n)) (k : J → ℕ)

open scoped Classical in
theorem run_of_counts (steps : (D.processData h T).SmallSteps) (htau : 0 ≤ τ)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    {err small core : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * τ + ((D.processData h T).badFactor + 1) * τ₁ + core ≤ T.epsilon / 6)
    (fine : err + small ≤ T.epsilon / 50) (pos : 0 ≤ D.interaction + b)
    (enough : D.cost h T (b := b) ≤ τ + 3 * core / 10 + small + T.epsilon / 50)
    (miss : ∀ i, ∀ v ∈ Y i, (∑ j, T.sigma j) * ((D.menu h).missedAt v).card / d ≤ err)
    {a u v D₀ L : ℕ} (support : D.RowSupport D₀)
    (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (coreCap : ∀ p ∈ (D.processData h T).active, (F.core p.2.2.1).card ≤ L)
    (maskMass : ∀ p, 1 + (D.interaction + b * F.cap p) ≤ 6 * d)
    (sets : ∀ i, Y i ⊆ (D.menu h).real ∧ ((Y i).card : ℝ) ≤ d)
    (vertices : ∀ y ∈ (D.menu h).real, (readers univ Y y).card ≤ a)
    (loads : ∀ j, (U j ∩ (D.processData h T).active).card ≤ u)
    (reverseLoads : ∀ p ∈ (D.processData h T).active, (readers univ U p).card ≤ v)
    {l : ℕ}
    (numeric : let W := D.processData h T
               let M := Zones.maskCap n (Fintype.card C) D₀ L
               let lim := dependencyLimit (2 * ((d + 1) * (Fintype.card C * routeCap n D₀)))
                 (max (d * (Fintype.card C * routeCap n D₀ * M)) u) (M * (2 * a) + v) R
               W.momentPrice (12 * W.budgetConstant) l ≤
                 localRisk lim * (2 * W.epsilon / 3) ^ (2 * l) ∧ W.OpenBudget U k (localRisk lim)) :
    let W := D.processData h T
    ∃ table, W.process.recipe.calibrated table ∧
      ∃ x, W.GoodRun table (F.kept W) Y U k x ∧
        ∀ c y, ((testsAt n c (endsIn (F.core y))).filter
          (fun p => F.kept W p x)).card ≤ F.k y := by
  let W := D.processData h T
  have counts := F.screened_counts h T roots support coreCap Y U sets vertices loads reverseLoads
  refine D.screened_run h T F Y U k steps htau endtime nonneg scale fine pos enough
    miss counts sets ?_ numeric.2
  intro table cal
  exact F.moment_budget W cal (fun q => ((D.menu h).weight_bound q).2)
    roots maskMass Y sets numeric.1

end
end TotalColoring.Oriented.System
