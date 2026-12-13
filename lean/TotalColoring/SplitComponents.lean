import TotalColoring.SplitEdges
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Section 3. Split a disconnected set at one of its components.
No internal edge crosses the cut, so signed sums add exactly. -/

namespace TotalColoring.Split

open Finset SimpleGraph
open scoped Classical

variable {V : Type} (G : SimpleGraph V)

private theorem separate (S : Finset V) (ne : S.Nonempty)
    (disconnected : ¬(G.induce (S : Set V)).Connected) :
    ∃ P : V → Prop, (∃ x ∈ S, P x) ∧ (∃ y ∈ S, ¬P y) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → (P x ↔ P y) := by
  obtain ⟨x, hx⟩ := ne
  let H := G.induce (S : Set V)
  let u : ↥(S : Set V) := ⟨x, hx⟩
  have fail : ¬∀ v, H.Reachable u v := fun h =>
    disconnected (H.connected_iff_exists_forall_reachable.mpr ⟨u, h⟩)
  obtain ⟨v, hv⟩ := not_forall.mp fail
  let P (y : V) := ∃ hy : y ∈ S, H.Reachable u ⟨y, hy⟩
  refine ⟨P, ⟨x, hx, hx, .rfl⟩, ⟨v.val, v.property, fun ⟨_, h⟩ => hv h⟩, ?_⟩
  intro y hy z hz adj
  have step : H.Adj ⟨y, hy⟩ ⟨z, hz⟩ := adj
  exact ⟨fun ⟨_, h⟩ => ⟨hz, h.trans step.reachable⟩,
    fun ⟨_, h⟩ => ⟨hy, h.trans step.symm.reachable⟩⟩

variable [DecidableEq V] (E : Finset (V × V))

def internal (S : Finset V) := E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

private theorem internal_filter (S : Finset V) (P : V → Prop) [DecidablePred P]
    (same : ∀ e ∈ internal E S, P e.1 ↔ P e.2) :
    internal E (S.filter P) = (internal E S).filter fun e => P e.1 := by
  ext e
  constructor
  · intro h
    obtain ⟨he, h₁, h₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he, (mem_filter.mp h₁).1, (mem_filter.mp h₂).1⟩,
      (mem_filter.mp h₁).2⟩
  · intro h
    obtain ⟨he, hp⟩ := mem_filter.mp h
    obtain ⟨hE, h₁, h₂⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hE, mem_filter.mpr ⟨h₁, hp⟩, mem_filter.mpr ⟨h₂, (same e he).mp hp⟩⟩

theorem aggregate (adj : ∀ e ∈ E, G.Adj e.1 e.2) (w : V × V → ℝ) {N : ℕ} {a : ℝ}
    (bound : ∀ S : Finset V, S.Nonempty → S.card ≤ N → (G.induce (S : Set V)).Connected →
      |∑ e ∈ internal E S, w e| ≤ a * S.card)
    (S : Finset V) (size : S.card ≤ N) : |∑ e ∈ internal E S, w e| ≤ a * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp [internal]
    by_cases connected : (G.induce (S : Set V)).Connected
    · exact bound S ne size connected
    obtain ⟨P, ⟨x, hx, px⟩, ⟨y, hy, py⟩, along⟩ := separate G S ne connected
    let T := S.filter P
    let U := S.filter fun z => ¬P z
    have ts : T ⊂ S := ⟨filter_subset _ _, fun h => py (mem_filter.mp (h hy)).2⟩
    have us : U ⊂ S := ⟨filter_subset _ _, fun h => (mem_filter.mp (h hx)).2 px⟩
    have same (e) (he : e ∈ internal E S) : P e.1 ↔ P e.2 := by
      obtain ⟨h, p, q⟩ := mem_filter.mp he
      exact along _ p _ q (adj e h)
    have add : (∑ e ∈ internal E T, w e) + (∑ e ∈ internal E U, w e) =
        ∑ e ∈ internal E S, w e := by
      rw [internal_filter E S P same, internal_filter E S (fun z => ¬P z)
        (fun e h => not_congr (same e h))]
      exact sum_filter_add_sum_filter_not _ _ _
    have count : T.card + U.card = S.card := card_filter_add_card_filter_not P
    rw [← add]
    refine (abs_add_le _ _).trans ((add_le_add (ih T ts ((card_le_card ts.1).trans size))
      (ih U us ((card_le_card us.1).trans size))).trans_eq ?_)
    rw [← mul_add, ← Nat.cast_add, count]

theorem internal_cap [Fintype V] [DecidableRel G.Adj] (h : Orients G E) {k : ℕ}
    (degree : ∀ x, G.degree x ≤ k) (S : Finset V) : (internal E S).card ≤ k * S.card := by
  have sub : internal E S ⊆ S.biUnion (outgoing E) := by
    intro e he
    obtain ⟨hE, hx, _⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨e.1, hx, mem_filter.mpr ⟨hE, rfl⟩⟩
  have cap (x : V) (_ : x ∈ S) : (outgoing E x).card ≤ k :=
    (Nat.le_add_right _ _).trans ((h.degrees x).le.trans (degree x))
  exact ((card_le_card sub).trans card_biUnion_le).trans
    ((sum_le_sum cap).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm]))

end TotalColoring.Split
