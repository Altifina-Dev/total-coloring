import MultiProjection.Data
import MultiIteration.Effect

/-! Charges when projecting a stage. Each inserted slot can occur
in at most one matching. The regular tests already bound the total
number of artificial incidences needed after the switches. -/

namespace MultiTotal.Projection

open Finset Division Iteration TotalColoring.Split
open scoped Classical

variable {V E : Type} [DecidableEq E]

theorem used_erase (G : Graph V E) {t : ℕ} (M : Fin t → Finset E)
    (dis : Pairwise fun i j => Disjoint (M i) (M j)) (S U : Finset E) (x : V) :
    used G M S x ≤ used G M (S \ U) x + (G.star U x).card := by
  let D (c : Fin t) := G.star (M c ∩ U) x
  have pair : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint D := by
    intro i _ j _ ne
    exact (dis ne).mono ((filter_subset _ _).trans inter_subset_left)
      ((filter_subset _ _).trans inter_subset_left)
  have sub : univ.biUnion D ⊆ G.star U x := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact filter_subset_filter (G.Inc x) inter_subset_right hi
  have limit : (∑ c, ((D c).card:ℝ)) ≤ (G.star U x).card := by
    rw [← Nat.cast_sum,← card_biUnion pair]
    exact Nat.cast_le.mpr (card_le_card sub)
  refine le_trans ?_ (add_le_add le_rfl limit)
  unfold used
  rw [← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  rw [← Nat.cast_add,Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro e he
  obtain ⟨hit,inc⟩ := G.mem_star.mp he
  obtain ⟨hm,hs⟩ := mem_inter.mp hit
  by_cases hu : e ∈ U
  · exact mem_union_right _ (G.mem_star.mpr ⟨mem_inter.mpr ⟨hm,hu⟩,inc⟩)
  · exact mem_union_left _ (G.mem_star.mpr ⟨mem_inter.mpr ⟨hm,mem_sdiff.mpr ⟨hs,hu⟩⟩,inc⟩)

variable {I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype I] [Fintype J] [DecidableEq J]
    {T : Frame P C} {L Z : I → Finset V} {w : I → ℝ} {H : Finset (Finset V)}
    {A O S K U : Finset E} {N g j l k a : ℕ} {b z : ℝ} {Q : V → Finset E} {r : V → ℕ}
    {x : Batch T A L Z H N j (2^l) k b}

theorem regular_erased (c : Effect T L Z w A O S H g j l N k b z x Q K U r)
    (e : Regular P L Z H T.D N a) (Y : Finset V) (hy : Y ∈ H) :
    (∑ y ∈ Y, (r y:ℝ)) ≤ Restore.rate T.D N (2^l) T.μ (20*z) * Y.card + err T.D :=
  c.switched.test c.chosen Y (e.sets Y hy).1 (tasks_recv T A L Z hy)

end MultiTotal.Projection
