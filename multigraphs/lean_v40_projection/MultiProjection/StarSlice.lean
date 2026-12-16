import MultiCopies.Legal

/-! Projection retains every copied incidence and discards only the
additional names. For disjoint color classes the loss summed over all
classes is at most the degree in the additional graph. -/

namespace MultiTotal.Projection

open Finset Layers
open scoped Classical

variable {V E F K I : Type} (G : Graph V E) (H : Graph (K × V) F)

theorem star_slice_inter [Fintype K] [DecidableEq E] [DecidableEq ((K × E) ⊕ F)]
    (B : Finset ((K × E) ⊕ F)) (k : K) (x : V) (D : Finset E) :
    (G.star (edgeSlice B k ∩ D) x).card =
      ((graph G H).star (B ∩ copies K F D) (k,x)).card := by
  have eq : edgeSlice (B ∩ copies K F D) k = edgeSlice B k ∩ D := by
    ext e
    rw [mem_edgeSlice,mem_inter,inl_mem_copies,mem_inter,mem_edgeSlice]
  rw [star_edgeSlice G H inter_subset_right,card_map,eq]

theorem star_slice_eq (B : Finset ((K × E) ⊕ F)) (k : K) (x : V) :
    ((graph G H).star B (k,x)).card =
      (G.star (edgeSlice B k) x).card + (H.star B.toRight (k,x)).card := by
  have eq : (graph G H).star B (k,x) =
      ((G.star (edgeSlice B k) x).map (put k)).disjSum (H.star B.toRight (k,x)) := by
    ext e
    rcases e with ⟨j,e⟩ | f
    · rw [Graph.mem_star,inc_inl,inl_mem_disjSum,mem_map_put,Graph.mem_star,mem_edgeSlice]
      by_cases h : j = k <;> simp [h]
    · rw [Graph.mem_star,inc_inr,inr_mem_disjSum,Graph.mem_star,mem_toRight]
  rw [eq,card_disjSum,card_map]

variable [Fintype I] (M : I → Finset ((K × E) ⊕ F))

theorem star_slice_le (k : K) (x : V) :
    (∑ c, ((G.star (edgeSlice (M c) k) x).card:ℝ)) ≤
      ∑ c, (((graph G H).star (M c) (k,x)).card:ℝ) := by
  refine sum_le_sum fun c _ => Nat.cast_le.mpr ?_
  rw [star_slice_eq]
  exact Nat.le_add_right _ _

theorem star_slice_cost [Fintype F] (dis : Pairwise fun i j => Disjoint (M i) (M j))
    (k : K) (x : V) :
    (∑ c, (((graph G H).star (M c) (k,x)).card:ℝ)) ≤
      (∑ c, ((G.star (edgeSlice (M c) k) x).card:ℝ)) + H.deg (k,x) := by
  let R (c : I) := H.star (M c).toRight (k,x)
  have pair : (↑(univ : Finset I) : Set I).PairwiseDisjoint R := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun f hi hj => ?_
    exact disjoint_left.mp (dis ne) (mem_toRight.mp (H.mem_star.mp hi).1)
      (mem_toRight.mp (H.mem_star.mp hj).1)
  have sub : univ.biUnion R ⊆ H.star univ (k,x) := by
    intro f hf
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
    exact H.mem_star.mpr ⟨mem_univ _,(H.mem_star.mp hi).2⟩
  have bound : (∑ c, (R c).card) ≤ H.deg (k,x) := by
    rw [← card_biUnion pair]
    exact card_le_card sub
  simp only [star_slice_eq,Nat.cast_add,sum_add_distrib]
  exact add_le_add le_rfl (by simpa only [Nat.cast_sum] using Nat.cast_le (α := ℝ) |>.mpr bound)

end MultiTotal.Projection
