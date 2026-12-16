import MultiHolder.Light
import TotalColoring.RouteJoint

/-!
# Screening and contact restrictions for a multigraph menu

Adapt the v66 ScreenOutcome and RouteJoint composition to the menu of
the multigraph support. The charges for fixed transfers still use
selection rates, while collisions use opening rates.
-/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

section Screen

variable {Z V C I J : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R) (F : D.Zones b) (Y : I → Finset (Site V C n))

def multi_cost :=
  let v := (D.multiProcess h T).budgetConstant / d
  v * Fintype.card C * (v * (D.interaction + b))

theorem multi_at_vertex {err small core : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * τ + ((D.multiProcess h T).badFactor + 1) * τ₁ + core ≤ T.epsilon / 6)
    (fine : err + small ≤ T.epsilon / 50) (pos : 0 ≤ D.interaction + b)
    (enough : D.multi_cost h T (b := b) ≤ τ + 3 * core / 10 + small + T.epsilon / 50)
    (miss : ∀ i, ∀ v ∈ Y i, (∑ j, T.sigma j) * ((D.multiMenu h).missedAt v).card / d ≤ err) :
    (D.multiMenu h).VertexLoss T (F.kept (D.multiProcess h T)) Y err small core := by
  let M := D.multiMenu h
  let W := D.multiProcess h T
  refine ⟨nonneg, scale, fine, miss, ?_⟩
  intro table calibrated i v _
  have bound : ∑ p ∈ M.graph.incident v, M.full p ≤ (Fintype.card C : ℝ) := by
    simpa only [mul_one] using M.graph.incident_mass M.full M.nonneg M.upper v
  exact (F.calibrated_loss W table calibrated (fun q => (M.weight_bound q).2)
    (M.graph.incident v) pos bound).trans enough

variable [Fintype I] [Fintype J] (U : J → Finset (Trial V C n)) (k : J → ℕ)

theorem multi_screened_run (steps : (D.multiProcess h T).SmallSteps) (htau : 0 ≤ τ)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    {err small core : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * τ + ((D.multiProcess h T).badFactor + 1) * τ₁ + core ≤ T.epsilon / 6)
    (fine : err + small ≤ T.epsilon / 50) (pos : 0 ≤ D.interaction + b)
    (enough : D.multi_cost h T (b := b) ≤ τ + 3 * core / 10 + small + T.epsilon / 50)
    (miss : ∀ i, ∀ v ∈ Y i, (∑ j, T.sigma j) * ((D.multiMenu h).missedAt v).card / d ≤ err)
    {a r q : ℕ} (counts : (D.multiProcess h T).Counts F.inspect Y U a r q)
    (sets : ∀ i, Y i ⊆ (D.multiMenu h).real ∧ ((Y i).card : ℝ) ≤ d)
    (moment : ∀ table, (D.multiProcess h T).process.recipe.calibrated table →
      (D.multiProcess h T).MomentBudget table (F.kept (D.multiProcess h T)) Y
        (localRisk (dependencyLimit a r q R)))
    (load : (D.multiProcess h T).OpenBudget U k (localRisk (dependencyLimit a r q R))) :
    let W := D.multiProcess h T
    ∃ table, W.process.recipe.calibrated table ∧
      ∃ x, W.GoodRun table (F.kept W) Y U k x ∧
        ∀ c y, ((testsAt n c (endsIn (F.core y))).filter
          (fun p => F.kept W p x)).card ≤ F.k y := by
  let W := D.multiProcess h T
  have loss := D.multi_at_vertex h T F Y nonneg scale fine pos enough miss
  obtain ⟨table, cal, x, good⟩ :=
    (D.multiMenu h).exists_good_run T (F.kept W) F.inspect Y U k steps D.distinct htau
      endtime (F.retained W) (fun p _ => F.reads W p) counts sets loss moment load
  exact ⟨table, cal, x, good, F.capacity W.schedule R x⟩

end Screen

variable {Z V C I J P : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype I] [Fintype J] [Fintype P]
    {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B b : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R) (F : D.Zones b) (H : Transfers V C)
    (E : ContactData (Trial V C n) V C P)
    (Y : I → Finset (Site V C n)) (U : J → Finset (Trial V C n)) (k : J → ℕ)

abbrev multi_survivors :=
  let W := D.multiProcess h T
  E.joint W (H.clean F W)

theorem multi_contact_run (steps : (D.multiProcess h T).SmallSteps) (htau : 0 ≤ τ)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8)
    {err small core t : ℝ} (nonneg : 0 ≤ core)
    (scale : 2 * τ + ((D.multiProcess h T).badFactor + 1) * τ₁ + core ≤ T.epsilon / 6)
    (fine : err + small ≤ T.epsilon / 50) (pos : 0 ≤ D.interaction + b)
    (enough : D.multi_cost h T (b := b) + (∑ i, T.sigma i) / d * t ≤ τ + 3 * core / 10 + small)
    (miss : ∀ i, ∀ v ∈ Y i, (∑ j, T.sigma j) * ((D.multiMenu h).missedAt v).card / d ≤ err)
    (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (sets : ∀ i, Y i ⊆ (D.multiMenu h).real ∧ ((Y i).card : ℝ) ≤ d)
    (transfer : let W := D.multiProcess h T
                ∀ i, ∀ v ∈ Y i, ∑ p ∈ (W.graph.incident v).filter
                  (fun p => ¬H.safe p), W.weight p ≤ t)
    (tails : let W := D.multiProcess h T
             ∀ table, W.process.recipe.calibrated table → ∀ p,
               E.ForcedTail W (fun q y => W.schedule.selected R y q) table p)
    {a r q : ℕ} (counts : (D.multiProcess h T).Counts (E.jointMask F.inspect) Y
      (Sum.elim U E.tests) a r q)
    {m l : ℝ} (budget : E.Budget (D.multiProcess h T) F.inspect l m
      (localRisk (dependencyLimit a r q R)))
    (load : (D.multiProcess h T).OpenBudget U k (localRisk (dependencyLimit a r q R))) :
    let W := D.multiProcess h T
    let K := D.multi_survivors h T F H E
    ∃ table, W.process.recipe.calibrated table ∧
      ∃ x, W.GoodRun table K Y U k x ∧
        (∀ c s, E.load K c s E.θ x ≤ E.ν) ∧
        (∀ c y, ((testsAt n c (endsIn (F.core y))).filter (fun p => K p x)).card ≤ F.k y) ∧
        (∀ p, K p x → H.safe p ∧ 0 < full S D.weights p) ∧
        ∀ p q, K p x → K q x → q ≠ p →
          (q.1 = p.1 → Disjoint (visits p) (visits q)) ∧
          ∀ e ∈ jumpsOf p, ∀ i, ¬StoppedWalk.sameEdge e.1 e.2
            (q.2.2.2.2 i).1 (q.2.2.2.2 i).2 := by
  let W := D.multiProcess h T
  let K := D.multi_survivors h T F H E
  have dom (p) : W.weight p ≤ full S D.weights p := ((D.multiMenu h).weight_bound p).2
  have base (table) (cal : W.process.recipe.calibrated table) (i) (v) (hv : v ∈ Y i) :
      ∑ p ∈ W.graph.incident v, table.source.law.prob
        (fun x => W.schedule.selected R x p ∧ ¬H.clean F W p x) ≤ τ + 3 * core / 10 + small := by
    let M := D.multiMenu h
    have mass : ∑ p ∈ M.graph.incident v, M.full p ≤ (Fintype.card C : ℝ) := by
      simpa only [mul_one] using M.graph.incident_mass M.full M.nonneg M.upper v
    exact (H.loss F W cal dom _ pos mass (transfer i v hv)).trans enough
  obtain ⟨table, cal, x, good, light⟩ := E.calibrated (D.multiMenu h) T (H.clean F W)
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
