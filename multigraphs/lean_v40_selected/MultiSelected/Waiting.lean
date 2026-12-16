import MultiSelected.Real
import TotalColoring.FlowWaitingTests
import TotalColoring.SwitchClasses

/-! Selection outside the sites already missed by transferred
matchings. We keep the entire successful record, including the
tests for individual parts. Based on FlowZonesHolders in v66. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction
open scoped Classical
noncomputable section

private theorem waiting_hit {V C I : Type} {n : ℕ} (S : Finset V)
    (ends : C → Finset V) (Y : I → Finset (Site V C n)) {i : I} {p : Site V C n}
    (hp : p ∈ waitingTests S ends Y i) :
    p ∈ Y i ∧ ∃ v ∈ S, p = Sum.inl v ∧ ∀ c, v ∉ ends c :=
  mem_filter.mp hp

variable {Z V C I J P : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype I] [Fintype J] [Fintype P]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R) (F : D.Zones b) (H : Transfers V C)
    (Y : I → Finset (Site V C n)) (U : J → Finset (Trial V C n)) (k : J → ℕ)

abbrev multi_transferMass (v : V) :=
  ∑ p ∈ ((D.multiProcess h T).graph.incident (.inl v)).filter (fun p => ¬H.safe p),
    (D.multiProcess h T).weight p

def MultiRun (ends : C → Finset V) (weight : P → V → ℝ) (ν θ' : ℝ)
    (K : Trial V C n → Prop) : Prop :=
  let W := D.multiProcess h T
  D.Pack H K ∧
  ∃ (table : BitTable (Trial V C n) R) (z : Run (Trial V C n) R)
    (keep : Trial V C n → Run (Trial V C n) R → Prop),
    K = (fun p => keep p z) ∧ W.process.recipe.calibrated table ∧
    W.GoodRun table keep (waitingTests S ends Y) U k z ∧
    (∀ p, K p → W.schedule.selected R z p) ∧
    (∀ c y, ((testsAt n c (endsIn (F.core y))).filter K).card ≤ F.k y) ∧
    ∃ (nn : ∀ s v, 0 ≤ weight s v) (t : ℝ) (le : t ≤ θ') (pos : 0 ≤ ν),
      ∀ c s, (realContacts S n weight nn t θ' ν le pos).load keep c s θ' z ≤ ν

set_option maxHeartbeats 2400000 in
theorem multi_waiting (ends : C → Finset V)
    (steps : (D.multiProcess h T).SmallSteps) (htau : 0 ≤ τ)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    {err small core t : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * τ + ((D.multiProcess h T).badFactor + 1) * τ₁ + core ≤ T.epsilon / 6)
    (fine : err + small ≤ T.epsilon / 50) (pos : 0 ≤ D.interaction + b)
    (enough : D.multi_cost h T (b := b) + (∑ i, T.sigma i) / d * t ≤ τ + 3 * core / 10 + small)
    (miss : ∀ i, ∀ v ∈ Y i, (∑ j, T.sigma j) * ((D.multiMenu h).missedAt v).card / d ≤ err)
    (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (sets : ∀ i, Y i ⊆ (D.multiMenu h).real ∧ ((Y i).card : ℝ) ≤ d)
    (transfer : ∀ i, ∀ v ∈ S, Sum.inl v ∈ Y i → (∀ c, v ∉ ends c) →
      D.multi_transferMass h T H v ≤ t)
    (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t₀ θ' ν a L δ E₀ m H₀ : ℝ} (le : t₀ ≤ θ') (cut : 0 < t₀)
    (tiny : 2 * t₀ ≤ 1) (cutEq : (d : ℝ) * t₀ ^ 16 = 1)
    (rows : ∀ v, ∑ s, weight s v ≤ 1)
    (ha : 0 ≤ a) (mass : ∀ s, ∑ v ∈ S, weight s v ≤ a * d)
    (mean : (∑ i, T.sigma i) * a ≤ ν / 4)
    (numbers : (D.multiProcess h T).TailNumbers τ₁ θ' ν a L δ E₀ m H₀)
    {K L₀ M N a₀ u u' : ℕ}
    (parts : ∀ s, (univ.filter fun v => weight s v ≠ 0).card ≤ M)
    (touches : ∀ v, (univ.filter fun s => weight s v ≠ 0).card ≤ N)
    (support : D.RowSupport K)
    (size : ∀ p ∈ (D.multiProcess h T).active, (F.core p.2.2.1).card ≤ L₀)
    (maskMass : ∀ p, 1 + (D.interaction + b * F.cap p) ≤ 6 * d)
    (vertices : ∀ v ∈ (D.multiMenu h).real, (readers univ Y v).card ≤ a₀)
    (loads : ∀ i, (U i ∩ (D.multiProcess h T).active).card ≤ u)
    (reverseLoads : ∀ p ∈ (D.multiProcess h T).active, (readers univ U p).card ≤ u')
    {c e : ℕ} (supportSize : K ≤ c * d ^ e)
    (coreSize : L₀ + 2 * N * M * Fintype.card C ≤ c * d ^ e)
    (colors : Fintype.card C ≤ c * d ^ e) (testSize : a₀ ≤ c * d ^ e)
    (loadSize : max u (M * (Fintype.card C * routeCap n K)) ≤ c * d ^ e)
    (uses : u' + 2 * N ≤ c * d ^ e)
    (large : ContactData.budgetThreshold R (Zones.growthExponent n R e) ν T.epsilon
      (lambdaBeta T.epsilon T.gamma) ((Zones.growthCoefficient n R c : ℝ) + 1) 6 ≤ d)
    {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η) (threshold : openThreshold n R c e μ η ≤ d)
    (caps : ∀ i, OpenCap d (k i) μ η
      (lambdaBeta T.epsilon T.gamma * (∑ p ∈ U i, full S D.weights p) / d))
    : ∃ K, D.MultiRun h T F H Y U k ends weight ν θ' K := by
  let Y' := waitingTests S ends Y
  have sub (i : I) : Y' i ⊆ Y i := waitingTests_sub S ends Y i
  have sets' (i : I) : Y' i ⊆ (D.multiMenu h).real ∧ ((Y' i).card : ℝ) ≤ d :=
    ⟨Subset.trans (sub i) (sets i).1, (Nat.cast_le.mpr (card_le_card (sub i))).trans (sets i).2⟩
  have readers' (v) (hv : v ∈ (D.multiMenu h).real) : (readers univ Y' v).card ≤ a₀ :=
    (waitingTests_readers S ends Y v).trans (vertices v hv)
  have reduced : let W := D.multiProcess h T
                 ∀ i, ∀ v ∈ Y' i, ∑ p ∈ (W.graph.incident v).filter
                   (fun p => ¬H.safe p), W.weight p ≤ t := by
    intro W i v hv
    obtain ⟨hit, y, live, rfl, out⟩ := waiting_hit S ends Y hv
    exact transfer i y live hit out
  obtain ⟨table, cal, z, good, light, terminal, allowed, separate⟩ :=
    D.multi_real_run h T F H Y' U k steps htau endtime nonneg scale fine pos enough
      (fun i v hv => miss i v (sub i hv)) roots sets' reduced weight nn le cut tiny cutEq rows ha mass mean numbers
      parts touches support size maskMass readers' loads reverseLoads supportSize coreSize
      colors testSize loadSize uses large hμ hη threshold caps
  let W := D.multiProcess h T
  let E := realContacts (C := C) S n weight nn t₀ θ' ν le numbers.pos.le
  let keep := D.multi_survivors h T F H E
  let P₀ := fun p => keep p z
  have Z₀ : D.Pack H P₀ := ⟨allowed, separate⟩
  have sel (p) (hp : P₀ p) : W.schedule.selected R z p := hp.2.1
  exact ⟨P₀,Z₀,table,z,keep,rfl,cal,good,sel,terminal,nn,t₀,le,numbers.pos.le,light⟩

end
end TotalColoring.Oriented.System
