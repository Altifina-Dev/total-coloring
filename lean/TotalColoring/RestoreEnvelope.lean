import TotalColoring.RestoreStagePrune
import TotalColoring.RestoreClone

/-! The union of the previous graph and the restored graph keeps
all earlier additions. At each vertex only the new neighbors outside
the copied input graph can increase the degree or the excess. -/

namespace TotalColoring.Restore

open Finset SimpleGraph

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

private theorem envelope_cover (G F : SimpleGraph V) (H : SimpleGraph (C × V))
    [DecidableRel G.Adj] [DecidableRel F.Adj] [DecidableRel H.Adj] (sub : G ≤ F)
    (i : C) (x : V) :
    (clone C F ⊔ H).neighborFinset (i, x) ⊆ layer i (F.neighborFinset x) ∪
      (H.neighborFinset (i, x)).filter fun z => ¬(i = z.1 ∧ G.Adj x z.2) := by
  intro z hz
  rw [mem_neighborFinset, sup_adj] at hz
  rw [mem_union, mem_layer, mem_neighborFinset]
  rcases hz with old | new
  · exact .inl old
  · by_cases inside : i = z.1 ∧ G.Adj x z.2
    · exact .inl ⟨inside.1, sub inside.2⟩
    · exact .inr (mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr new, inside⟩)

theorem envelope_degree (G F : SimpleGraph V) (H : SimpleGraph (C × V))
    [DecidableRel G.Adj] [DecidableRel F.Adj] [DecidableRel H.Adj]
    (w : V → ℕ) (sub : G ≤ F)
    (cost : ∀ i x,
      ((H.neighborFinset (i, x)).filter fun z => ¬(i = z.1 ∧ G.Adj x z.2)).card ≤ w x)
    (i : C) (x : V) : (clone C F ⊔ H).degree (i, x) ≤ F.degree x + w x := by
  have count := (card_le_card (envelope_cover G F H sub i x)).trans (card_union_le _ _)
  rw [card_layer, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at count
  exact count.trans (Nat.add_le_add_left (cost i x) _)

theorem envelope_excess (G D F : SimpleGraph V) (H : SimpleGraph (C × V))
    [DecidableRel G.Adj] [DecidableRel D.Adj] [DecidableRel F.Adj] [DecidableRel H.Adj]
    (w : V → ℕ) (sub : G ≤ F)
    (cost : ∀ i x,
      ((H.neighborFinset (i, x)).filter fun z => ¬(i = z.1 ∧ G.Adj x z.2)).card ≤ w x)
    (i : C) (x : V) :
    excess (clone C F ⊔ H) (clone C D) (i, x) ≤ excess F D x + w x := by
  let extra := (H.neighborFinset (i, x)).filter fun z => ¬(i = z.1 ∧ G.Adj x z.2)
  have cover : (clone C F ⊔ H).neighborFinset (i, x) \ (clone C D).neighborFinset (i, x) ⊆
      layer i (F.neighborFinset x \ D.neighborFinset x) ∪ extra := by
    intro z hz
    obtain ⟨hit, miss⟩ := mem_sdiff.mp hz
    rw [clone_neighbors, mem_layer] at miss
    rcases mem_union.mp (envelope_cover G F H sub i x hit) with old | new
    · obtain ⟨same, edge⟩ := (mem_layer _ _ _).mp old
      exact mem_union.mpr (.inl ((mem_layer _ _ _).mpr
        ⟨same, mem_sdiff.mpr ⟨edge, fun h => miss ⟨same, h⟩⟩⟩))
    · exact mem_union.mpr (.inr new)
  have count := (card_le_card cover).trans (card_union_le _ _)
  rw [card_layer] at count
  exact count.trans (Nat.add_le_add_left (cost i x) _)

theorem excess_restore (G D : SimpleGraph V) (H : SimpleGraph (C × V))
    [DecidableRel G.Adj] [DecidableRel D.Adj] [DecidableRel H.Adj]
    (w : V → ℕ)
    (cost : ∀ i x,
      ((H.neighborFinset (i, x)).filter fun z => ¬(i = z.1 ∧ G.Adj x z.2)).card ≤ w x)
    (i : C) (x : V) : excess H (clone C D) (i, x) ≤ excess G D x + w x :=
  (excess_mono (clone C G ⊔ H) H (clone C D) le_sup_right (i, x)).trans
    (envelope_excess G D G H w le_rfl cost i x)

end TotalColoring.Restore
