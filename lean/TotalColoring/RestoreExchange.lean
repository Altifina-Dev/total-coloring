import TotalColoring.RestoreExchangeRows

/-! The two helper endpoints each lose and gain one incident edge.
All occurrences of the request endpoints add to their degrees. -/

namespace TotalColoring.Restore

open Finset SimpleGraph
open scoped Classical

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

theorem swap_degree (G : SimpleGraph V) [DecidableRel G.Adj] (x y u v : I → V)
    (distinct : ∀ i j, u i ≠ v j) (iu : Function.Injective u) (iv : Function.Injective v)
    (away : ∀ i j, u i ≠ x j ∧ u i ≠ y j ∧ v i ≠ x j ∧ v i ≠ y j)
    (old : ∀ i, G.Adj (u i) (v i))
    (fresh : ∀ i, ¬ G.Adj (x i) (v i) ∧ ¬ G.Adj (u i) (y i)) (z : V) :
    (swapGraph G x y u v).degree z = G.degree z +
      (univ.filter fun i => x i = z).card + (univ.filter fun i => y i = z).card := by
  have xv (i j : I) : x i ≠ v j := Ne.symm (away j i).2.2.1
  have uy (i j : I) : u i ≠ y j := (away i j).2.1
  have row : (swapGraph G x y u v).neighborFinset z =
      (G.neighborFinset z \ linkRow u v z) ∪ (linkRow x v z ∪ linkRow u y z) := by
    ext w
    simp only [mem_neighborFinset, swap_adj, mem_union, mem_sdiff, mem_linkRow]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨adj, _⟩ | e | e
    · exact adj.ne
    · exact e.ne fun i => xv i i
    · exact e.ne fun i => uy i i
  have sub : linkRow u v z ⊆ G.neighborFinset z := by
    intro w hw
    exact (G.mem_neighborFinset z w).mpr ((mem_linkRow.mp hw).adj old)
  have dis : Disjoint (G.neighborFinset z \ linkRow u v z) (linkRow x v z ∪ linkRow u y z) := by
    refine disjoint_left.mpr ?_
    intro w hw h
    have e := (G.mem_neighborFinset z w).mp (mem_sdiff.mp hw).1
    rcases mem_union.mp h with left | right
    · exact (mem_linkRow.mp left).fresh (fun i => (fresh i).1) e
    · exact (mem_linkRow.mp right).fresh (fun i => (fresh i).2) e
  have sep : Disjoint (linkRow x v z) (linkRow u y z) := by
    refine disjoint_left.mpr ?_
    intro w hw hy
    exact (mem_linkRow.mp hw).separate (fun i j => (away j i).1)
      (fun i j => distinct j i) (mem_linkRow.mp hy)
  have le := card_le_card sub
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, row,
    card_union_of_disjoint dis, card_union_of_disjoint sep, card_sdiff_of_subset sub,
    linkRow_card xv (fun _ _ _ e => iv e), linkRow_card uy (fun _ _ e _ => iu e)]
  rw [linkRow_card distinct (fun _ _ e _ => iu e)] at le ⊢
  omega

end TotalColoring.Restore
