import MultiCopies.Legal
import MultiFactors.Cell

/-! Any selection of names has the same original-edge tests as
its restriction to the indicated slice. This also applies to the
cut of every union of cells in that slice. -/

namespace MultiTotal.Entry

open Finset Division Layers
open scoped Classical

variable {V E F K J : Type} {G : Graph V E} {p : ℕ} [Fintype K]
    (P : Plan G J p) (H : Graph (K × V) F) (lab : (K × V) → F → Fin p → Bool)
    (A : Finset ((K × E) ⊕ F)) (k : K)

local notation "Q" => plan P H (fun _ => False) lab

theorem filter_slice (t : CellTest V J) :
    A.filter (cellMatch (graph G H) (Q).X (Q).W (Q).cell (Q).side
      (Q).realEdge (copyTest k t)) =
      ((edgeSlice A k).filter (cellMatch G P.X P.W P.cell P.side P.realEdge t)).map
        (edge F k) := by
  ext e
  rcases e with ⟨l,e⟩ | f
  · simp only [mem_filter,plan_match,mem_map_edge,mem_edgeSlice]
    by_cases h : l = k <;> simp [h]
  · have fake : (Q).realEdge (.inr f) = False := rfl
    simp [cellMatch,fake]

theorem count_slice (t : CellTest V J) :
    (Q).count A (copyTest k t) = P.count (edgeSlice A k) t := by
  rw [Plan.count,filter_slice,card_map]
  rfl

theorem wall_slice (I : Finset J) :
    (Q).wall A (I.map (put k)) = P.wall (edgeSlice A k) I := by
  have cut (i : J) : (Q).count A (.cut (k,i)) = P.count (edgeSlice A k) (.cut i) :=
    count_slice P H lab A k (.cut i)
  have pair (i j : J) : (Q).count A (.between (k,i) (k,j)) =
      P.count (edgeSlice A k) (.between i j) :=
    count_slice P H lab A k (.between i j)
  rw [Plan.wall_eq,Plan.wall_eq]
  simp only [sum_map,put_apply,cut,pair]

end MultiTotal.Entry
