import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Max

/-! Grow a connected set inside a larger connected set by following
a walk to its first exit. A maximum packing of sets of the prescribed
size then leaves no connected set of that size or larger. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [DecidableEq V]

theorem connected_size (G : SimpleGraph V) {W : Finset V}
    (conn : (G.induce (W : Set V)).Connected) {n : ℕ} (pos : 0 < n) (le : n ≤ W.card) :
    ∃ S ⊆ W, S.card = n ∧ (G.induce (S : Set V)).Connected := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      obtain ⟨x, hx⟩ := card_pos.mp (pos.trans_le le)
      refine ⟨{x}, singleton_subset_iff.mpr hx, card_singleton x, ?_⟩
      rw [coe_singleton]
      exact Connected.of_subsingleton
    obtain ⟨S, sub, size, sc⟩ := ih (Nat.pos_of_ne_zero hn) (by omega)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨y, hy, outside⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < W.card by omega)
    obtain ⟨path⟩ := conn.preconnected ⟨x, sub hx⟩ ⟨y, hy⟩
    obtain ⟨d, _, here, there⟩ := path.exists_boundary_dart {v | v.val ∈ S} hx outside
    let z := d.toProd.2.val
    have fresh : z ∉ S := there
    have step : G.Adj z d.toProd.1.val := d.adj.symm
    refine ⟨insert z S, insert_subset d.toProd.2.property sub, ?_, ?_⟩
    · rw [card_insert_of_notMem fresh, size]
    · rw [coe_insert, ← Set.singleton_union]
      exact connected_induce_union Preconnected.of_subsingleton sc.preconnected
        (Set.mem_singleton z) here step

theorem pack [Fintype V] (G : SimpleGraph V) {n : ℕ} (pos : 0 < n) :
    ∃ A : Finset (Finset V),
      (∀ S ∈ A, S.card = n ∧ (G.induce (S : Set V)).Connected) ∧
      (∀ U ∈ A, ∀ T ∈ A, U ≠ T → Disjoint U T) ∧
      ∀ W : Finset V, (G.induce (W : Set V)).Connected →
        (∀ S ∈ A, Disjoint S W) → W.card < n := by
  let families := univ.filter fun A : Finset (Finset V) =>
    (A : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ S ∈ A, S.card = n ∧ (G.induce (S : Set V)).Connected
  have ne : families.Nonempty := ⟨∅, by simp [families]⟩
  obtain ⟨A, hA, best⟩ := exists_max_image families card ne
  obtain ⟨separate, good⟩ := (mem_filter.mp hA).2
  refine ⟨A, good, fun _ hu _ ht h => separate hu ht h, ?_⟩
  intro W conn away
  by_contra! big
  obtain ⟨S, sub, size, sc⟩ := connected_size G conn pos big
  have free (T : Finset V) (ht : T ∈ A) : Disjoint S T := (away T ht).symm.mono_left sub
  have fresh : S ∉ A := by
    intro hs
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by rwa [size])
    exact disjoint_left.mp (free S hs) hx hx
  have larger : insert S A ∈ families := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨separate, fun T ht _ => free T ht⟩
    · intro T ht
      rcases mem_insert.mp ht with rfl | old
      · exact ⟨size, sc⟩
      · exact good T old
  have contradiction := best _ larger
  rw [card_insert_of_notMem fresh] at contradiction
  omega

end TotalColoring.Round
