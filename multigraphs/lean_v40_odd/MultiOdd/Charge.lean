import MultiOdd.Potential

/-! A group only uses slack at its own vertices and cut edges
with both ends in the group. This leaves the other terms available. -/

namespace MultiTotal.Odd

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)

def charge (U S : Finset V) : ℝ :=
  (∑ x ∈ U ∩ S, slack G p x) + (G.boundary U ∩ G.inside S).card

variable {U S T : Finset V}

theorem split_sum (deg : ∀ x, G.deg x + 1 ≤ p) {A B : Finset V} (left : A ⊆ U)
    (right : B ⊆ U) (apart : Disjoint A B) :
    (∑ x ∈ A, slack G p x) + (∑ x ∈ B, slack G p x) ≤ ∑ x ∈ U, slack G p x := by
  rw [← sum_union apart]
  exact sum_le_sum_of_subset_of_nonneg (union_subset left right)
    (fun x _ _ => zero_le_one.trans (slack_one G p deg x))

theorem split_card {D F : Finset E} (left : D ⊆ G.boundary U) (right : F ⊆ G.boundary U)
    (apart : Disjoint D F) : (D.card:ℝ) + F.card ≤ (G.boundary U).card := by
  rw [← Nat.cast_add,← card_union_of_disjoint apart]
  exact Nat.cast_le.mpr (card_le_card (union_subset left right))

theorem charge_pair (deg : ∀ x, G.deg x + 1 ≤ p) (apart : Disjoint S T) :
    charge G p U S + charge G p U T ≤ phi G p U := by
  have edges : Disjoint (G.inside S) (G.inside T) := by
    refine disjoint_left.mpr fun e he hf => ?_
    exact disjoint_left.mp apart (mem_filter.mp he).2.1 (mem_filter.mp hf).2.1
  unfold charge phi
  rw [add_add_add_comm]
  exact add_le_add (split_sum G p deg inter_subset_left inter_subset_left
    (apart.mono inter_subset_right inter_subset_right))
      (split_card G inter_subset_left inter_subset_left
        (edges.mono inter_subset_right inter_subset_right))

theorem charge_outside (deg : ∀ x, G.deg x + 1 ≤ p) :
    charge G p U S + (∑ x ∈ U \ S, slack G p x) ≤ phi G p U := by
  have apart : Disjoint (U ∩ S) (U \ S) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  unfold charge phi
  rw [add_right_comm]
  exact add_le_add (split_sum G p deg inter_subset_left sdiff_subset apart)
    (Nat.cast_le.mpr (card_le_card inter_subset_left))

theorem charge_count (deg : ∀ x, G.deg x + 1 ≤ p) :
    charge G p U S + ((U \ S).card:ℝ) ≤ phi G p U :=
  (add_le_add le_rfl (slack_sum G p deg _)).trans (charge_outside G p deg)

theorem charge_vertex (deg : ∀ x, G.deg x + 1 ≤ p) {x : V} (hx : x ∈ U \ S) :
    charge G p U S + slack G p x ≤ phi G p U := by
  refine le_trans ?_ (charge_outside G p (S := S) deg)
  exact add_le_add le_rfl (single_le_sum
    (fun y _ => zero_le_one.trans (slack_one G p deg y)) hx)

theorem charge_edge (deg : ∀ x, G.deg x + 1 ≤ p) {D : Finset E}
    (cut : D ⊆ G.boundary U) (out : Disjoint D (G.inside S)) :
    charge G p U S + (D.card:ℝ) ≤ phi G p U := by
  unfold charge phi
  rw [add_assoc]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun x _ _ => zero_le_one.trans (slack_one G p deg x))) ?_
  exact split_card G inter_subset_left cut (out.symm.mono_left inter_subset_right)

end
end MultiTotal.Odd
