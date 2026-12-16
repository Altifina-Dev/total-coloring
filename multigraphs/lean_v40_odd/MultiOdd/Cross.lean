import MultiOdd.Pairs
import Mathlib.Data.Fintype.BigOperators

/-!
Only the names internal to the representatives are counted here. The
bundles to the center can therefore be counted separately.
-/

namespace MultiTotal.Odd

open Finset Graph
open scoped Classical

variable {V E C D : Type} [Fintype E] [Fintype C] [Fintype D]
    (G : Graph V E)

theorem crossing_inside (f : C ↪ V) (g : D ↪ V) (U S : Finset V)
    (left : ∀ i, f i ∈ S) (right : ∀ j, g j ∈ S) :
    crossing G f g U ⊆ G.inside S := by
  intro e he
  obtain ⟨i,j,_,_,b⟩ := (mem_crossing G f g U).mp he
  have hi := left i
  have hj := right j
  rw [inside,mem_filter,and_iff_right (mem_univ _)]
  simp only [bundle,Inc] at b
  grind

theorem ordinary_cross (f : C ↪ V) (U : Finset V) {t : ℕ}
    (h : ∀ i j, i ≠ j → t ≤ (G.bundle (f i) (f j)).card) :
    (present f U).card * (Fintype.card C - (present f U).card) * t ≤
      (G.boundary U ∩ G.inside (univ.map f)).card := by
  have sub : ∀ i, f i ∈ univ.map f := fun i => mem_map.mpr ⟨i,mem_univ _,rfl⟩
  rw [Nat.mul_comm _ t]
  exact (ordinary_count G f U h).trans (card_le_card (subset_inter
    (crossing_subset G f f U) (crossing_inside G f f U _ sub sub)))

theorem present_sum (f : C ⊕ D ↪ V) (U : Finset V) :
    (present f U).card =
      (present (Function.Embedding.inl.trans f) U).card +
      (present (Function.Embedding.inr.trans f) U).card := by
  simp only [present,card_filter,Fintype.sum_sum_type]
  rfl

theorem paired_cross (f : C ⊕ D ↪ V) (U : Finset V) {t : ℕ}
    (h : ∀ i j, t ≤ (G.bundle (f (.inl i)) (f (.inr j))).card) :
    ((present (Function.Embedding.inl.trans f) U).card *
      (Fintype.card D - (present (Function.Embedding.inr.trans f) U).card) +
      (present (Function.Embedding.inr.trans f) U).card *
      (Fintype.card C - (present (Function.Embedding.inl.trans f) U).card)) * t ≤
      (G.boundary U ∩ G.inside (univ.map f)).card := by
  let l : C ↪ V := Function.Embedding.inl.trans f
  let r : D ↪ V := Function.Embedding.inr.trans f
  have left : ∀ i, l i ∈ univ.map f := fun i => mem_map.mpr ⟨.inl i,mem_univ _,rfl⟩
  have right : ∀ j, r j ∈ univ.map f := fun j => mem_map.mpr ⟨.inr j,mem_univ _,rfl⟩
  have sep : ∀ i j, l i ≠ r j := fun i j eq =>
    Sum.inl_ne_inr (f.injective (show f (.inl i) = f (.inr j) from eq))
  rw [Nat.mul_comm _ t]
  exact (paired_count G l r U sep h).trans (card_le_card (subset_inter
    (pairedCrossing_subset G l r U) (union_subset (crossing_inside G l r U _ left right)
      (crossing_inside G r l U _ right left))))

end MultiTotal.Odd
