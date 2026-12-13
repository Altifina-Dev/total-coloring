import TotalColoring.OddReduction

/-! The odd-degree reduction indexes a vertex by its original
name and then its copy. Interchanging those coordinates preserves
the degree and the number of edges leaving each copy. -/

namespace TotalColoring.Reserve

open Finset SimpleGraph

variable {V : Type} [Fintype V]

theorem swap_counts (H : SimpleGraph (V × Bool)) [DecidableRel H.Adj]
    (P : SimpleGraph (Bool × V)) [DecidableRel P.Adj]
    (same : ∀ i j x y, P.Adj (i, x) (j, y) ↔ H.Adj (x, i) (y, j)) (i : Bool) (x : V) :
    P.degree (i, x) = H.degree (x, i) ∧
    ((P.neighborFinset (i, x)).filter fun z => i ≠ z.1).card = EvenHost.artificial H i x := by
  let e := (Equiv.prodComm V Bool).toEmbedding
  have eq : P.neighborFinset (i, x) = (H.neighborFinset (x, i)).map e := by
    ext ⟨j, y⟩
    rw [mem_neighborFinset, same, mem_map]
    constructor
    · intro adj
      exact ⟨(y, j), (H.mem_neighborFinset _ _).mpr adj, rfl⟩
    · rintro ⟨⟨z, k⟩, hz, he⟩
      change (k, z) = (j, y) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact (H.mem_neighborFinset _ _).mp hz
  constructor
  · rw [← card_neighborFinset_eq_degree, eq, card_map, card_neighborFinset_eq_degree]
  · rw [eq, filter_map, card_map, EvenHost.artificial]
    apply congrArg Finset.card
    apply filter_congr
    intro z _
    exact ne_comm

end TotalColoring.Reserve
