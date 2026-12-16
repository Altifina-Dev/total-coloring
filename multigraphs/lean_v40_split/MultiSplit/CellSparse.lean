import MultiSplit.CellTests

/-!
# Column bound for the cell counts

For fixed ordered endpoints each of the seven kinds of test can
occur at most once. Counting both orders still leaves room in the
allowance of twenty for these tests.
-/

namespace MultiTotal.Division

open Finset
open scoped Classical

variable {V E J : Type} [Fintype V] [Fintype J] (G : Graph V E) (X W : Finset V)
    (cell : V → Option J) (side : V → Bool) (realEdge : E → Prop)

private def kind : CellTest V J → ℕ
  | .reps _ => 0
  | .group _ _ => 1
  | .shore _ _ _ => 2
  | .single _ _ => 3
  | .into _ _ => 4
  | .cut _ => 5
  | .between _ _ => 6

private theorem ordered (x y : V) :
    (univ.filter fun t : CellTest V J => t.forward X W cell side x y).card ≤ 7 := by
  rw [← card_range 7]
  refine card_le_card_of_injOn kind ?_ ?_
  · intro t _
    apply mem_range.mpr
    cases t <;> norm_num [kind]
  · intro t ht u hu eq
    have a := (mem_filter.mp ht).2
    have b := (mem_filter.mp hu).2
    cases t <;> cases u <;> simp [kind] at eq
    all_goals simp only [CellTest.forward] at a b
    all_goals grind

theorem cell_support (e : E) :
    (univ.filter fun t => cellMatch G X W cell side realEdge t e).card ≤ 14 := by
  let D (x y) := univ.filter fun t : CellTest V J => t.forward X W cell side x y
  have sub : (univ.filter fun t => cellMatch G X W cell side realEdge t e) ⊆
      D (G.a e) (G.b e) ∪ D (G.b e) (G.a e) := by
    intro t ht
    rcases (mem_filter.mp ht).2.2 with a | b
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,b⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (ordered X W cell side _ _) (ordered X W cell side _ _)))

theorem cell_sparse (e : E) : (∑ t, |cellWeight G X W cell side realEdge t e|) ≤ 20 := by
  let H := univ.filter fun t => cellMatch G X W cell side realEdge t e
  have eq : (∑ t, |cellWeight G X W cell side realEdge t e|) = (H.card:ℝ) := by
    rw [show H = univ.filter fun t => cellMatch G X W cell side realEdge t e from rfl,
      card_filter,Nat.cast_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : cellMatch G X W cell side realEdge t e <;> simp [cellWeight,h]
  rw [eq]
  have size : H.card ≤ 14 := cell_support G X W cell side realEdge e
  exact_mod_cast (show H.card ≤ 20 by omega)

end MultiTotal.Division
