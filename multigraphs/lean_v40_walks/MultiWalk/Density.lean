import MultiWalk.Transfer

/-! The two density estimates entering Lemma 9.1. Virtual edges
first force the loss on deleting ordinary padding to be small.
Restoring edges inside whole cores leaves the cut unchanged. -/

namespace MultiTotal.Walk

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [DecidableEq V] [Fintype E] [DecidableEq E]

theorem padding_cut (G : Graph V E) (H Z : Finset E) (T O : Finset V) {D : ℝ}
    (sub : Z ⊆ H)
    (degree : ∀ x ∈ O, 0.9 * D ≤ (G.star Z x).card)
    (inside : 2 * Factor.count G Z T ≤ 0.05 * D * (T ∩ O).card) :
    0.85 * D * (T ∩ O).card ≤ ((H ∩ G.boundary T).card : ℝ) := by
  have large : 0.9 * D * (T ∩ O).card ≤ ∑ x ∈ T, ((G.star Z x).card : ℝ) := by
    calc
      _ = ∑ _x ∈ T ∩ O, 0.9 * D := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ x ∈ T ∩ O, ((G.star Z x).card : ℝ) :=
        sum_le_sum fun x hx => degree x (mem_inter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _
  rw [degree_sum] at large
  have le : ((Z ∩ G.boundary T).card : ℝ) ≤ (H ∩ G.boundary T).card :=
    Nat.cast_le.mpr (card_le_card (inter_subset_inter sub (Subset.refl _)))
  linarith only [large,le,inside]

omit [DecidableEq V] in
theorem restore_cut (G : Graph V E) (H K : Finset E) (O X : Finset V)
    (C : I → Finset V)
    (restored : ∀ e ∈ K \ H, (G.a e ∈ O ∧ G.b e ∈ O) ∨ ∃ i, G.a e ∈ C i ∧ G.b e ∈ C i)
    (clean : Disjoint X O) (whole : ∀ i, C i ⊆ X ∨ Disjoint (C i) X) :
    K ∩ G.boundary X ⊆ H ∩ G.boundary X := by
  intro e he
  obtain ⟨orig,cross⟩ := mem_inter.mp he
  refine mem_inter.mpr ⟨?_,cross⟩
  by_contra off
  have ne := (mem_filter.mp cross).2
  rcases restored e (mem_sdiff.mpr ⟨orig,off⟩) with ⟨a,b⟩|⟨i,a,b⟩
  · exact ne (iff_of_false (disjoint_left.mp clean.symm a) (disjoint_left.mp clean.symm b))
  rcases whole i with yes|no
  · exact ne (iff_of_true (yes a) (yes b))
  exact ne (iff_of_false (disjoint_left.mp no a) (disjoint_left.mp no b))

omit [DecidableEq V] in
theorem density_cut (G : Graph V E) (H K : Finset E) (O X : Finset V)
    (C : I → Finset V) {D β : ℝ}
    (restored : ∀ e ∈ K \ H, (G.a e ∈ O ∧ G.b e ∈ O) ∨ ∃ i, G.a e ∈ C i ∧ G.b e ∈ C i)
    (clean : Disjoint X O) (whole : ∀ i, C i ⊆ X ∨ Disjoint (C i) X)
    (reg : ∀ x ∉ O, (G.star K x).card = D)
    (density : 2 * Factor.count G K X ≤ (1 - β) * D * X.card) :
    β * D * X.card ≤ ((H ∩ G.boundary X).card : ℝ) := by
  have eq := degree_sum G K X
  have same : (∑ x ∈ X, ((G.star K x).card : ℝ)) = (X.card : ℝ) * D :=
    (sum_congr rfl fun x hx => reg x (disjoint_left.mp clean hx)).trans
      (by rw [sum_const,nsmul_eq_mul])
  have le : ((K ∩ G.boundary X).card : ℝ) ≤ (H ∩ G.boundary X).card :=
    Nat.cast_le.mpr (card_le_card (restore_cut G H K O X C restored clean whole))
  linarith only [eq,same,le,density]

end
end MultiTotal.Walk
