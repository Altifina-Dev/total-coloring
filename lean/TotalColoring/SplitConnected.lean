import Overfull.ExpansionWalks
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Count connected sets containing a fixed vertex by closed walks.
Start with the vertex alone. While the walk misses a vertex of the
set, connectivity gives an edge from the support to a new vertex.
Insert a two-step excursion along that edge and back. -/

namespace TotalColoring.Split

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

private theorem crossing {U W : Finset V} {x : V} (hx : x ∈ U) (start : x ∈ W)
    (conn : (G.induce (U : Set V)).Connected) (small : W.card < U.card) :
    ∃ a ∈ W, ∃ b ∈ U, b ∉ W ∧ G.Adj a b := by
  obtain ⟨y, hy, outside⟩ := exists_mem_notMem_of_card_lt_card small
  by_contra no
  have along (a b : ↥(U : Set V)) (p : (G.induce (U : Set V)).Walk a b) :
      a.val ∈ W → b.val ∈ W := by
    induction p with
    | nil => exact id
    | @cons a b _ edge _ ih =>
      intro ha
      apply ih
      exact by_contra fun hb => no ⟨a.val, ha, b.val, b.property, hb, edge⟩
  obtain ⟨p⟩ := conn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  exact outside (along _ _ p start)

variable [DecidableEq V]

private theorem at_start {a b z : V} (p : G.Walk a b) (edge : G.Adj a z) :
    ∃ q : G.Walk a b, q.length = p.length + 2 ∧
      q.support.toFinset = insert z p.support.toFinset := by
  refine ⟨.cons edge (.cons edge.symm p), rfl, ?_⟩
  rw [Walk.support_cons, Walk.support_cons, List.toFinset_cons, List.toFinset_cons,
    Finset.insert_comm, insert_eq_of_mem (List.mem_toFinset.mpr p.start_mem_support)]

private theorem excursion {a b y z : V} (p : G.Walk a b) (hy : y ∈ p.support)
    (edge : G.Adj y z) :
    ∃ q : G.Walk a b, q.length = p.length + 2 ∧
      q.support.toFinset = insert z p.support.toFinset := by
  induction p with
  | @nil a =>
    have eq : y = a := by simpa using hy
    subst y
    exact at_start .nil edge
  | @cons a b c e p ih =>
    rw [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact at_start (.cons e p) edge
    obtain ⟨q, len, supp⟩ := ih hy
    refine ⟨.cons e q, ?_, ?_⟩
    · rw [Walk.length_cons, Walk.length_cons, len]
    · rw [Walk.support_cons, Walk.support_cons, List.toFinset_cons, List.toFinset_cons, supp,
        Finset.insert_comm]

theorem connected_walk {x : V} {U : Finset V} (hx : x ∈ U)
    (conn : (G.induce (U : Set V)).Connected) :
    ∃ p : G.Walk x x, p.length = 2 * (U.card - 1) ∧ p.support.toFinset = U := by
  have build (k : ℕ) (hk : k < U.card) :
      ∃ p : G.Walk x x, p.length = 2 * k ∧ p.support.toFinset ⊆ U ∧
        p.support.toFinset.card = k + 1 := by
    induction k with
    | zero => exact ⟨.nil, by simp, by simp [hx], by simp⟩
    | succ k ih =>
      obtain ⟨p, len, sub, count⟩ := ih (by omega)
      obtain ⟨a, ha, z, hz, fresh, edge⟩ := crossing hx (List.mem_toFinset.mpr p.start_mem_support)
        conn (by omega)
      obtain ⟨q, len', supp⟩ := excursion p (List.mem_toFinset.mp ha) edge
      refine ⟨q, by omega, ?_, ?_⟩
      · rw [supp]
        exact insert_subset_iff.mpr ⟨hz, sub⟩
      · rw [supp, card_insert_of_notMem fresh, count]
  have pos := card_pos.mpr (show U.Nonempty from ⟨x, hx⟩)
  obtain ⟨p, len, sub, count⟩ := build (U.card - 1) (by omega)
  exact ⟨p, len, eq_of_subset_of_card_le sub (by omega)⟩

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (maxdeg : ∀ x, G.degree x ≤ d)

include maxdeg

private theorem walk_bound (n : ℕ) (x y : V) :
    (G.finsetWalkLength n x y).card ≤ d ^ n := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = y
    · subst y
      simp [SimpleGraph.finsetWalkLength]
    · simp [SimpleGraph.finsetWalkLength, h]
  | succ n ih =>
    rw [Overfull.Expansion.walk_count_rec]
    refine (sum_le_sum (s := G.neighborFinset x) (fun z _ => ih z)).trans ?_
    rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, pow_succ']
    exact Nat.mul_le_mul_right _ (maxdeg x)

theorem connected_count (x : V) (t : ℕ) :
    (univ.filter fun U : Finset V => U.card = t ∧ x ∈ U ∧
      (G.induce (U : Set V)).Connected).card ≤ d ^ (2 * (t - 1)) := by
  let walks := G.finsetWalkLength (2 * (t - 1)) x x
  have cover : (univ.filter fun U : Finset V => U.card = t ∧ x ∈ U ∧
      (G.induce (U : Set V)).Connected) ⊆ walks.image (fun p => p.support.toFinset) := by
    intro U hU
    obtain ⟨_, size, hx, conn⟩ := mem_filter.mp hU
    obtain ⟨p, len, supp⟩ := connected_walk hx conn
    rw [size] at len
    exact mem_image.mpr ⟨p, mem_finsetWalkLength_iff.mpr len, supp⟩
  exact (card_le_card cover).trans (card_image_le.trans (walk_bound G maxdeg _ x x))

theorem connected_count_le (hd : 0 < d) (x : V) (t : ℕ) :
    (univ.filter fun U : Finset V => U.card = t ∧ x ∈ U ∧
      (G.induce (U : Set V)).Connected).card ≤ d ^ (2 * t) :=
  (connected_count G maxdeg x t).trans (Nat.pow_le_pow_right hd (by omega))

end TotalColoring.Split
