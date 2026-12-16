import MultiProjection.StarSlice
import MultiEntry.Restrict

/-! A joining name is the original vertex at which it was inserted.
Consequently, a test loses at most one incidence at each of its joined
vertices over all colors together. -/

namespace MultiTotal.Restriction

open Finset Layers Projection

variable {V E : Type} (G : Graph V E)

theorem join_degree (M : Finset ((Bool × E) ⊕ V)) (k : Bool) (x : V) :
    (G.star (edgeSlice M k) x).card ≤ ((graph G (Entry.pair V)).star M (k,x)).card :=
  (Entry.restrict_degree G M k x).1

theorem join_loss [DecidableEq V] [Fintype E] {t : ℕ} {W : Finset V}
    (M : Fin t → Finset ((Bool × E) ⊕ V)) (dis : Pairwise fun i j => Disjoint (M i) (M j))
    (sub : ∀ i, M i ⊆ active Bool univ W) (k : Bool) (Y : Finset V) :
    (0 ≤ ∑ c, ∑ x ∈ Y, ((((graph G (Entry.pair V)).star (M c) (k,x)).card:ℝ) -
      (G.star (edgeSlice (M c) k) x).card)) ∧
    (∑ c, ∑ x ∈ Y, ((((graph G (Entry.pair V)).star (M c) (k,x)).card:ℝ) -
      (G.star (edgeSlice (M c) k) x).card)) ≤ (W ∩ Y).card := by
  let R (c : Fin t) := Y.filter fun x => x ∈ (M c).toRight
  have pair : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint R := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun x hi hj => ?_
    exact disjoint_left.mp (dis ne) (mem_toRight.mp (mem_filter.mp hi).2)
      (mem_toRight.mp (mem_filter.mp hj).2)
  have inside : univ.biUnion R ⊆ W ∩ Y := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨hy,hit⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨(inr_mem_active Bool univ W x).mp (sub i (mem_toRight.mp hit)),hy⟩
  have count (c : Fin t) : (∑ x ∈ Y, ((((graph G (Entry.pair V)).star (M c) (k,x)).card:ℝ) -
      (G.star (edgeSlice (M c) k) x).card)) = ((R c).card:ℝ) := by
    unfold R
    rw [card_filter,Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [star_slice_eq,Nat.cast_add,add_sub_cancel_left,Entry.pair_star]
  simp_rw [count]
  rw [← Nat.cast_sum,← card_biUnion pair]
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_le_card inside)⟩

end MultiTotal.Restriction
