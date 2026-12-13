import TotalColoring.SelectedRun
import TotalColoring.MomentThreshold
import TotalColoring.SelectionLocalGrowth

/-! A uniform degree suffices for the waiting-set moments when the
test counts have polynomial growth. Only the numerical tail comparisons
for the prescribed open-path caps are used. -/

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
theorem polynomial_run (steps : (D.processData h T).SmallSteps) (htau : 0 ≤ τ)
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
    {c e : ℕ} (supportSize : D₀ ≤ c * d ^ e) (coreSize : L ≤ c * d ^ e)
    (colors : Fintype.card C ≤ c * d ^ e) (testSize : a ≤ c * d ^ e)
    (loadSize : u ≤ c * d ^ e) (uses : v ≤ c * d ^ e)
    (large : (VacancyData.momentThreshold R (Zones.growthExponent n R e) T.epsilon
      (lambdaBeta T.epsilon T.gamma) (Zones.growthCoefficient n R c) : ℝ) ≤ d)
    (tails : ∀ i, ∃ t m : ℝ, 0 ≤ t ∧
        lambdaBeta T.epsilon T.gamma * (∑ p ∈ U i, full S D.weights p) / d ≤ m ∧
        Real.exp ((Real.exp t - 1) * m - t * k i) ≤
          1 / (4 * (((Zones.growthCoefficient n R c : ℝ) + 1) * (d : ℝ) ^
            Zones.growthExponent n R e))) :
    let W := D.processData h T
    ∃ table, W.process.recipe.calibrated table ∧
      ∃ x, W.GoodRun table (F.kept W) Y U k x ∧
        ∀ c y, ((testsAt n c (endsIn (F.core y))).filter
          (fun p => F.kept W p x)).card ≤ F.k y := by
  let W := D.processData h T
  have hd : 1 ≤ d := (by decide : 1 ≤ 5).trans h.big
  have growth := Zones.screenedLimit_growth n R hd supportSize coreSize colors testSize loadSize uses
  have risk := Zones.screened_risk n R hd supportSize coreSize colors testSize loadSize uses
  refine D.run_of_counts h T F Y U k steps htau endtime nonneg scale fine pos enough
    miss support roots coreCap maskMass sets vertices loads reverseLoads
    (l := Zones.growthExponent n R e + 1) ?_
  constructor
  · exact W.momentPrice_le_risk large (by
      change (Zones.screenedLimit n R d D₀ L (Fintype.card C) a u v : ℝ) ≤
        (Zones.growthCoefficient n R c : ℝ) * (d : ℝ) ^ Zones.growthExponent n R e
      exact_mod_cast growth)
  · intro i
    obtain ⟨t, m, nn, bound, tail⟩ := tails i
    refine ⟨t, m, nn, ?_, tail.trans risk⟩
    refine le_trans ?_ bound
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun p _ => ((D.menu h).weight_bound p).2)) W.budget_nn) W.positive.le

end
end TotalColoring.Oriented.System
