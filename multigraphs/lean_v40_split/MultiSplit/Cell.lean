import MultiSplit.CellSparse

/-!
# Cell tests on the edges set aside in Lemma 14.2

An edge set aside joins a high vertex to a representative in the
same cell and on the same side. A nonempty test on these edges
therefore picks all edges of one high vertex or all its parallel
edges to one representative. A cell cut or a pair of distinct
cells cannot meet this set.
-/

namespace MultiTotal.Division

open Finset
open scoped Classical

variable {V E J : Type} (G : Graph V E) (X W : Finset V)
    (cell : V → Option J) (side : V → Bool) (realEdge : E → Prop)

private def individual : CellTest V J → Bool
  | .single _ _ => true
  | _ => false

private theorem anchored (t : CellTest V J) (x y : V)
    (high : x ∈ W) (out : y ∉ X) (low : y ∉ W)
    (together : cell x = cell y) (same : side x = side y)
    (hit : t.forward X W cell side x y ∨ t.forward X W cell side y x)
    (z w : V) (high' : z ∈ W) (out' : w ∉ X) (low' : w ∉ W)
    (together' : cell z = cell w) (same' : side z = side w) :
    (t.forward X W cell side z w ∨ t.forward X W cell side w z) ↔
      z = x ∧ (individual t = true → w = y) := by
  cases t <;> simp only [CellTest.forward,individual] at hit ⊢
  all_goals grind

theorem cell_reserve [DecidableEq V] (R : Finset E) (u v : E → V)
    (reserve : ∀ e ∈ R, G.Joins e (u e) (v e) ∧ u e ∈ W ∧ v e ∉ X ∧ v e ∉ W ∧
      cell (u e) = cell (v e) ∧ side (u e) = side (v e) ∧ realEdge e)
    (t : CellTest V J) :
    (∀ e ∈ R, cellWeight G X W cell side realEdge t e = 0) ∨
    (∃ x ∈ W, ∀ e ∈ R, cellWeight G X W cell side realEdge t e =
      if u e = x then 1 else 0) ∨
    (∃ x ∈ W, ∃ y : V, ∀ e ∈ R, cellWeight G X W cell side realEdge t e =
      if (u e,v e) = (x,y) then 1 else 0) := by
  by_cases some : ∃ f ∈ R, cellMatch G X W cell side realEdge t f
  case neg => exact .inl fun e he => ite_eq_right (fun h => some ⟨e,he,h⟩)
  obtain ⟨f,hf,hit⟩ := some
  obtain ⟨join,high,out,low,together,same,real⟩ := reserve f hf
  have check := anchored X W cell side t (u f) (v f) high out low together same
    ((cell_join G X W cell side realEdge join real t).mp hit)
  have test (e) (he : e ∈ R) :
      cellMatch G X W cell side realEdge t e ↔ u e = u f ∧ (individual t = true → v e = v f) := by
    obtain ⟨edge,h,o,l,c,b,ok⟩ := reserve e he
    exact (cell_join G X W cell side realEdge edge ok t).trans (check _ _ h o l c b)
  by_cases point : individual t = true
  · refine .inr (.inr ⟨u f,high,v f,fun e he => ?_⟩)
    simp [cellWeight,test e he,point]
  · refine .inr (.inl ⟨u f,high,fun e he => ?_⟩)
    simp [cellWeight,test e he,point]

end MultiTotal.Division
