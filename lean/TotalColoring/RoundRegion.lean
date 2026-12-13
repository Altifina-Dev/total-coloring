import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-! A connected region of an induced graph can also be viewed as a
maximal connected subset in the original vertex type. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U T R : Finset V}

structure Region (G : SimpleGraph V) (R U : Finset V) : Prop where
  sub : U ⊆ R
  conn : (G.induce (U : Set V)).Connected
  full : ∀ T : Finset V, U ⊆ T → T ⊆ R → (G.induce (T : Set V)).Connected → T ⊆ U

theorem Region.absorb (h : Region G R U) (sub : T ⊆ R)
    (conn : (G.induce (T : Set V)).Connected) {x : V} (hx : x ∈ U) (tx : x ∈ T) : T ⊆ U := by
  refine Subset.trans (show T ⊆ U ∪ T from subset_union_right) ?_
  apply h.full _ subset_union_left (union_subset h.sub sub)
  rw [coe_union]
  exact induce_union_connected h.conn.preconnected conn.preconnected ⟨x, hx, tx⟩

theorem Region.separate (h : Region G R U) (g : Region G R T) (ne : U ≠ T) :
    Disjoint U T := by
  by_contra hit
  obtain ⟨x, hx, tx⟩ := not_disjoint_iff.mp hit
  exact ne (Subset.antisymm (g.absorb h.sub h.conn tx hx) (h.absorb g.sub g.conn hx tx))

theorem Region.closed (h : Region G R U) {x y : V} (hx : x ∈ U) (hy : y ∈ R)
    (adj : G.Adj x y) : y ∈ U := by
  have sub : ({x, y} : Finset V) ⊆ R := by
    exact insert_subset (h.sub hx) (singleton_subset_iff.mpr hy)
  have conn : (G.induce (({x, y} : Finset V) : Set V)).Connected := by
    rw [coe_insert, coe_singleton]
    exact induce_pair_connected_of_adj adj
  exact h.absorb sub conn hx (by simp) (by simp)

theorem region (G : SimpleGraph V) (R : Finset V) {x : V} (hx : x ∈ R) :
    ∃ U, x ∈ U ∧ Region G R U := by
  let A := R.powerset.filter fun S : Finset V => x ∈ S ∧ (G.induce (S : Set V)).Connected
  have unit : (G.induce (({x} : Finset V) : Set V)).Connected := by
    rw [coe_singleton]
    apply (G.induce {x}).connected_iff_exists_forall_reachable.mpr
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro ⟨y, hy⟩
    change y = x at hy
    subst y
    exact .rfl
  have mem : {x} ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), by simp, unit⟩
  obtain ⟨U, hU, high⟩ := A.exists_max_image card ⟨_, mem⟩
  obtain ⟨sub, hit, conn⟩ := mem_filter.mp hU
  refine ⟨U, hit, mem_powerset.mp sub, conn, ?_⟩
  intro T a b c
  have hT : T ∈ A := mem_filter.mpr ⟨mem_powerset.mpr b, a hit, c⟩
  exact (eq_of_subset_of_card_le a (high _ hT)).symm.subset

end TotalColoring.Round
