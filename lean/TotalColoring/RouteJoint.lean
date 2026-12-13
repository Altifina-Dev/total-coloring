import TotalColoring.ContactCalibrated
import TotalColoring.RouteTransfer

/-! Composition of the Section 8 tests on the oriented routes.
The input includes the local transfer weight and the conditional
contact estimate, as well as deterministic numerical bounds. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C I J P : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype I] [Fintype J] [Fintype P]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R) (F : D.Zones b) (H : Transfers V C)
    (E : ContactData (Trial V C n) V C P)
    (Y : I → Finset (Site V C n)) (U : J → Finset (Trial V C n)) (k : J → ℕ)

def realContacts (S : Finset V) (n : ℕ) (weight : P → V → ℝ)
    (nn : ∀ s v, 0 ≤ weight s v) (t θ ν : ℝ) (le : t ≤ θ) (pos : 0 ≤ ν) :
    ContactData (Trial V C n) V C P where
  ends p := ({p.2.1, p.2.2.1} : Finset V) ∩ S
  pair p := (card_le_card inter_subset_left).trans
    ((card_insert_le _ _).trans (by rw [card_singleton]))
  col p := p.1
  weight := weight
  nonneg := nn
  t := t
  θ := θ
  ν := ν
  ordered := le
  ν_nonneg := pos

abbrev survivors :=
  let W := D.processData h T
  E.joint W (H.clean F W)

theorem contact_run (steps : (D.processData h T).SmallSteps) (htau : 0 ≤ τ)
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
    (tails : let W := D.processData h T
             ∀ table, W.process.recipe.calibrated table → ∀ p,
               E.ForcedTail W (fun q y => W.schedule.selected R y q) table p)
    {a r q : ℕ} (counts : (D.processData h T).Counts (E.jointMask F.inspect) Y
      (Sum.elim U E.tests) a r q)
    {m l : ℝ} (budget : E.Budget (D.processData h T) F.inspect l m
      (localRisk (dependencyLimit a r q R)))
    (load : (D.processData h T).OpenBudget U k (localRisk (dependencyLimit a r q R))) :
    let W := D.processData h T
    let K := D.survivors h T F H E
    ∃ table, W.process.recipe.calibrated table ∧
      ∃ x, W.GoodRun table K Y U k x ∧
        (∀ c s, E.load K c s E.θ x ≤ E.ν) ∧
        (∀ c y, ((testsAt n c (endsIn (F.core y))).filter (fun p => K p x)).card ≤ F.k y) ∧
        (∀ p, K p x → H.safe p ∧ 0 < full S D.weights p) ∧
        ∀ p q, K p x → K q x → q ≠ p →
          (q.1 = p.1 → Disjoint (visits p) (visits q)) ∧
          ∀ e ∈ jumpsOf p, ∀ i, ¬StoppedWalk.sameEdge e.1 e.2
            (q.2.2.2.2 i).1 (q.2.2.2.2 i).2 := by
  let W := D.processData h T
  let K := D.survivors h T F H E
  have dom (p) : W.weight p ≤ full S D.weights p := ((D.menu h).weight_bound p).2
  have base (table) (cal : W.process.recipe.calibrated table) (i) (v) (hv : v ∈ Y i) :
      ∑ p ∈ W.graph.incident v, table.source.law.prob
        (fun x => W.schedule.selected R x p ∧ ¬H.clean F W p x) ≤ τ + 3 * core / 10 + small := by
    let M := D.menu h
    have mass : ∑ p ∈ M.graph.incident v, M.full p ≤ (Fintype.card C : ℝ) := by
      simpa only [mul_one] using M.graph.incident_mass M.full M.nonneg M.upper v
    exact (H.loss F W cal dom _ pos mass (transfer i v hv)).trans enough
  obtain ⟨table, cal, x, good, light⟩ := E.calibrated (D.menu h) T (H.clean F W)
    F.inspect Y U k steps D.distinct htau endtime (H.final_rule F W)
    (fun p => mem_insert_self _ _) (F.inspect_symm roots) counts sets nonneg scale
    fine miss base tails budget load
  have kept (p) (hp : K p x) : F.kept W p x := hp.1.1
  refine ⟨table, cal, x, good, light, ?_, ?_, ?_⟩
  · intro c y
    refine le_trans (card_le_card ?_) (F.capacity W.schedule R x c y)
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, kept p (mem_filter.mp hp).2⟩
  · intro p hp
    exact ⟨hp.1.2, lt_of_lt_of_le (mem_filter.mp (good.opened p hp).1).2 (dom p)⟩
  · intro p q hp hq ne
    exact F.separate W.schedule R x p q (kept _ hp) (kept _ hq) ne

end
end TotalColoring.Oriented.System
