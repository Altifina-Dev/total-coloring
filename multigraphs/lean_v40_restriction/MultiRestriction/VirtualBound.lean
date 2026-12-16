import MultiRestriction.Data

/-! Used virtual names and reserved virtual names occupy disjoint
subsets of the original star. Only the added pairs cost extra. -/

namespace MultiTotal.Restriction

open Finset Division Projection
open scoped Classical

variable {V E I J C : Type} {G : Graph V E} {p t : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {T : Frame P C}
    {L Z : I → Finset V} {A : Finset E} {M : Fin t → Finset E}
    {D F : Fin t → Finset (V × V)}

theorem Family.virtual_bound (h : Family T L Z A M D F) {R : Finset E}
    (dis : Disjoint A R) (x : V) {a : ℝ} (slots : added F x ≤ a) :
    used G M T.virtual x + added F x + (G.star (R ∩ T.virtual) x).card ≤
      ((G.star T.virtual x).card:ℝ) + a := by
  let B (c : Fin t) := G.star (M c ∩ T.virtual) x
  have pair : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint B := by
    intro i _ j _ ne
    exact (h.disjoint ne).mono ((filter_subset _ _).trans inter_subset_left)
      ((filter_subset _ _).trans inter_subset_left)
  have old : univ.biUnion B ⊆ G.star (A ∩ T.virtual) x := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact filter_subset_filter (G.Inc x) (inter_subset_inter (h.subset i) (Subset.refl _)) hi
  have sep : Disjoint (univ.biUnion B) (G.star (R ∩ T.virtual) x) :=
    dis.mono ((old.trans (filter_subset _ _)).trans inter_subset_left)
      ((filter_subset _ _).trans inter_subset_left)
  have sub : univ.biUnion B ∪ G.star (R ∩ T.virtual) x ⊆ G.star T.virtual x :=
    union_subset (old.trans (filter_subset_filter _ inter_subset_right))
      (filter_subset_filter _ inter_subset_right)
  rw [add_right_comm]
  refine add_le_add ?_ slots
  change (∑ c, ((B c).card:ℝ)) + (G.star (R ∩ T.virtual) x).card ≤ _
  rw [← Nat.cast_sum,← card_biUnion pair,← Nat.cast_add,← card_union_of_disjoint sep]
  exact Nat.cast_le.mpr (card_le_card sub)

end MultiTotal.Restriction
