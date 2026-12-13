import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! A connected component of maximum degree two has at most two
possible ends. Each vertex of degree at most one contributes at least
one to the deficit from twice the order. -/

namespace TotalColoring.Kempe

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]

theorem connected_ends_le (low : ∀ x, H.degree x ≤ 2) (conn : H.Connected) :
    (univ.filter fun x => H.degree x ≤ 1).card ≤ 2 := by
  have edges := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet] at edges
  have localBound (x : V) : (if H.degree x ≤ 1 then 1 else 0) + H.degree x ≤ 2 := by
    have := low x
    split <;> omega
  have count := sum_le_sum (s := univ) (fun x _ => localBound x)
  rw [sum_add_distrib, H.sum_degrees_eq_twice_card_edges, sum_const, smul_eq_mul,
    card_univ] at count
  rw [card_filter]
  omega

theorem ends_le (low : ∀ x, H.degree x ≤ 2) (c : H.ConnectedComponent) :
    (univ.filter fun x => H.connectedComponentMk x = c ∧ H.degree x ≤ 1).card ≤ 2 := by
  have same (x : c) : c.toSimpleGraph.degree x = H.degree x.val := by
    let e : c.toSimpleGraph.neighborSet x ≃ H.neighborSet x.val :=
      { toFun := fun y => ⟨y.val.val, y.property⟩
        invFun := fun y => ⟨⟨y.val, c.mem_supp_of_adj_mem_supp x.property y.property⟩, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← c.toSimpleGraph.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
    exact Fintype.card_congr e
  have bound := connected_ends_le c.toSimpleGraph
    (fun x => (same x).trans_le (low x.val)) c.connected_toSimpleGraph
  refine le_trans (le_of_eq ?_) bound
  apply card_bij (fun x hx => (⟨x, (mem_filter.mp hx).2.1⟩ : ↥c))
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [same]
    exact (mem_filter.mp hx).2.2
  · intro x _ y _ eq
    exact congrArg Subtype.val eq
  · intro x hx
    have small := (mem_filter.mp hx).2
    rw [same] at small
    exact ⟨x.val, mem_filter.mpr ⟨mem_univ _, x.property, small⟩, rfl⟩

end TotalColoring.Kempe
