import TotalColoring.RouteReal
import TotalColoring.SwitchPaint
import TotalColoring.SwitchBalance
import TotalColoring.SwitchCounts

/-! Section 8, from deterministic estimates to the changed matchings.
Waiting and change bounds are given for every supplied test. The
discrepancy bounds apply to each pair of parts on which shortcut
steps have opposite signs. -/

namespace TotalColoring.Oriented.System

open Finset Selection Extraction
open scoped Classical
noncomputable section

variable {Z V C I J P : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype I] [Fintype J] [Fintype P]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R) (F : D.Zones b) (H : Transfers V C)
    (Y : I → Finset (Site V C n)) (U : J → Finset (Trial V C n)) (k : J → ℕ)

variable {G₀ : SimpleGraph V} (old : Classes G₀ C) (mat : D.Realization H old)

structure AfterSwitch (weight : P → V → ℝ) (θ' ν : ℝ)
    (K : Trial V C n → Prop) (next : Classes G₀ C) : Prop where
  separated : Separated h T next
  label : ∀ x ∈ S, ∀ c, next.paint x = some c ↔ next.free c x
  proper : ∀ x y, (constraint G d θ X A).Adj x y → ∀ c,
    ¬(next.paint (j x) = some c ∧ next.paint (j y) = some c)
  light : ∀ c s, (∑ x ∈ S.filter (next.free c),
    if weight s x ≤ θ' then weight s x else 0) ≤ 2 * ν
  waiting : ∀ i, ∀ Y₀ ⊆ X, Y i = Y₀.map (j.trans (embed V C (Route V n))) →
    (((Y₀.filter fun x => next.paint (j x) = none).card) : ℝ) < T.epsilon * d
  stable : ∀ c x y, ¬changed K c x → (next.edge c x y ↔ old.edge c x y)
  colors : ∀ i x, (∀ p, K p → x ∈ visits p → p ∈ U i) →
    (univ.filter fun c => changed K c x).card < k i
  part : ∀ i c Q, (∀ p, K p → p.1 = c → ¬Disjoint (visits p) Q → p ∈ U i) →
    (Q.filter (changed K c)).card < (2 * n + 4) * k i
  discrepancy : ∀ Q Q', BalancedSteps D H old Q Q' → ∀ y, F.core y = Q ∪ Q' → ∀ c,
    |next.discrepancy Q Q' c - old.discrepancy Q Q' c| ≤ F.k y
  total : ∀ Q Q', BalancedSteps D H old Q Q' → ∀ i,
    (∀ p, K p → p.2.2.1 ∈ Q ∪ Q' → p ∈ U i) →
    (∑ c, |next.discrepancy Q Q' c - old.discrepancy Q Q' c|) < k i

theorem holders (steps : (D.processData h T).SmallSteps) (htau : 0 ≤ τ)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    {err small core t : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * τ + ((D.processData h T).badFactor + 1) * τ₁ + core ≤ T.epsilon / 6)
    (fine : err + small ≤ T.epsilon / 50) (pos : 0 ≤ D.interaction + b)
    (enough : D.cost h T (b := b) + (∑ i, T.sigma i) / d * t ≤ τ + 3 * core / 10 + small)
    (miss : ∀ i, ∀ v ∈ Y i, (∑ j, T.sigma j) * ((D.menu h).missedAt v).card / d ≤ err)
    (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (sets : ∀ i, Y i ⊆ (D.menu h).real ∧ ((Y i).card : ℝ) ≤ d)
    (transfer : let W := D.processData h T
                ∀ i, ∀ v ∈ Y i, ∑ p ∈ (W.graph.incident v).filter
                  (fun p => ¬H.safe p), W.weight p ≤ t)
    (weight : P → V → ℝ) (nn : ∀ s v, 0 ≤ weight s v)
    {t₀ θ' ν a L δ E₀ m H₀ : ℝ} (le : t₀ ≤ θ') (cut : 0 < t₀)
    (tiny : 2 * t₀ ≤ 1) (cutEq : (d : ℝ) * t₀ ^ 16 = 1)
    (rows : ∀ v, ∑ s, weight s v ≤ 1)
    (ha : 0 ≤ a) (mass : ∀ s, ∑ v ∈ S, weight s v ≤ a * d)
    (mean : (∑ i, T.sigma i) * a ≤ ν / 4)
    (numbers : (D.processData h T).TailNumbers τ₁ θ' ν a L δ E₀ m H₀)
    {K L₀ M N a₀ u u' : ℕ}
    (parts : ∀ s, (univ.filter fun v => weight s v ≠ 0).card ≤ M)
    (touches : ∀ v, (univ.filter fun s => weight s v ≠ 0).card ≤ N)
    (support : D.RowSupport K)
    (size : ∀ p ∈ (D.processData h T).active, (F.core p.2.2.1).card ≤ L₀)
    (maskMass : ∀ p, 1 + (D.interaction + b * F.cap p) ≤ 6 * d)
    (vertices : ∀ v ∈ (D.menu h).real, (readers univ Y v).card ≤ a₀)
    (loads : ∀ i, (U i ∩ (D.processData h T).active).card ≤ u)
    (reverseLoads : ∀ p ∈ (D.processData h T).active, (readers univ U p).card ≤ u')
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
    (pre : Protected h T H old)
    (previous : ∀ c s, (∑ x ∈ S.filter (old.free c),
      if weight s x ≤ θ' then weight s x else 0) ≤ ν) :
    ∃ (P₀ : Trial V C n → Prop) (Z₀ : D.Pack H P₀),
      D.AfterSwitch h T F H Y U k old weight θ' ν P₀ (Z₀.switched mat) := by
  obtain ⟨table, _, z, good, light, terminal, allowed, separate⟩ :=
    D.real_run h T F H Y U k steps htau endtime nonneg scale fine pos enough miss
      roots sets transfer weight nn le cut tiny cutEq rows ha mass mean numbers
      parts touches support size maskMass vertices loads reverseLoads supportSize coreSize
      colors testSize loadSize uses large hμ hη threshold caps
  let W := D.processData h T
  let E := realContacts (C := C) S n weight nn t₀ θ' ν le numbers.pos.le
  let keep := D.survivors h T F H E
  let P₀ := fun p => keep p z
  have Z₀ : D.Pack H P₀ := ⟨allowed, separate⟩
  have sel (p) (hp : P₀ p) : W.schedule.selected R z p := hp.2.1
  have sep := separated_switch h T P₀ z Z₀ mat pre sel
    (fun p hp => (mem_filter.mp (good.opened p hp).1).2)
  refine ⟨P₀, Z₀, {
    separated := sep
    label := fun _ hx => sep.painted h T hx
    proper := fun _ _ adj => sep.proper h T adj
    light := fun col s => switch_light keep z Z₀ mat weight nn le numbers.pos.le col s
      (previous col s) (light col s)
    waiting := ?_
    stable := fun _ _ _ off => Z₀.off_path mat off
    colors := changed_colors_lt good
    part := changed_vertices_lt good
    discrepancy := ?_
    total := ?_
  }⟩
  · intro i Y₀ sub eq
    have wait := good.waiting i
    rw [eq] at wait
    exact lt_of_le_of_lt (Nat.cast_le.mpr (switch_waiting h T keep z Z₀ mat Y₀ sub)) wait
  · intro Q Q' bal y eq col
    have bound := terminal col y
    rw [eq] at bound
    exact (Z₀.discrepancy_one mat Q Q' bal col).trans (Nat.cast_le.mpr bound)
  · intro Q Q' bal i cover
    exact lt_of_le_of_lt (Z₀.discrepancy_total mat Q Q' bal)
      (Nat.cast_lt.mpr (retained_card_lt good i (fun p => p.2.2.1 ∈ Q ∪ Q') cover))

end
end TotalColoring.Oriented.System
