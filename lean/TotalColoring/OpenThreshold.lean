import TotalColoring.PolynomialRun
import TotalColoring.OpenThresholdTail

/-! A uniform degree threshold for the open-path tests of Section 8.
The logarithmic and linear alternatives may vary from test to test. -/

namespace TotalColoring.Oriented.System

open Finset Selection
noncomputable section

def openThreshold (n R c e : ℕ) (M δ : ℝ) : ℕ :=
  OpenBound.threshold (4 * ((Zones.growthCoefficient n R c : ℝ) + 1))
    (Zones.growthExponent n R e) M δ

theorem openThreshold_spec {n R c e d k : ℕ} {M δ mean : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) (threshold : openThreshold n R c e M δ ≤ d)
    (cap : OpenCap d k M δ mean) :
    ∃ t m : ℝ, 0 ≤ t ∧ mean ≤ m ∧
      Real.exp ((Real.exp t - 1) * m - t * k) ≤
        1 / (4 * (((Zones.growthCoefficient n R c : ℝ) + 1) * (d : ℝ) ^
          Zones.growthExponent n R e)) := by
  have ha : 1 ≤ 4 * ((Zones.growthCoefficient n R c : ℝ) + 1) := by
    linarith only [Nat.cast_nonneg (α := ℝ) (Zones.growthCoefficient n R c)]
  obtain ⟨m, hm, risk⟩ := OpenBound.tail (E := Zones.growthExponent n R e) ha hM hδ threshold cap
  exact ⟨1, m, zero_le_one, hm, by simpa only [mul_assoc] using risk⟩

theorem exists_open_threshold (n R c e : ℕ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (k : ℕ) (mean : ℝ), OpenCap d k M δ mean →
      ∃ t m : ℝ, 0 ≤ t ∧ mean ≤ m ∧
        Real.exp ((Real.exp t - 1) * m - t * k) ≤
          1 / (4 * (((Zones.growthCoefficient n R c : ℝ) + 1) * (d : ℝ) ^
            Zones.growthExponent n R e)) :=
  ⟨openThreshold n R c e M δ, fun _ hd _ _ cap => openThreshold_spec hM hδ hd cap⟩

variable {Z V C I J : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R) (F : D.Zones b) (Y : I → Finset (Site V C n))

variable [Fintype I] [Fintype J] (U : J → Finset (Trial V C n)) (k : J → ℕ)

open scoped Classical in
theorem open_run (steps : (D.processData h T).SmallSteps) (htau : 0 ≤ τ)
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
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (threshold : openThreshold n R c e M δ ≤ d)
    (caps : ∀ i, OpenCap d (k i) M δ
      (lambdaBeta T.epsilon T.gamma * (∑ p ∈ U i, full S D.weights p) / d)) :
    let W := D.processData h T
    ∃ table, W.process.recipe.calibrated table ∧
      ∃ x, W.GoodRun table (F.kept W) Y U k x ∧
        ∀ c y, ((testsAt n c (endsIn (F.core y))).filter
          (fun p => F.kept W p x)).card ≤ F.k y := by
  exact D.polynomial_run h T F Y U k steps htau endtime nonneg scale fine pos enough
    miss support roots coreCap maskMass sets vertices loads reverseLoads
    supportSize coreSize colors testSize loadSize uses large
    (fun i => openThreshold_spec hM hδ threshold (caps i))

end
end TotalColoring.Oriented.System
