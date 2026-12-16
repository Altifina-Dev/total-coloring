import MultiPrepare.Pad
import MultiMain.ActualPads

/-! The long and short shores of each retained padding block, on the
vertices of the projected graph. Both are defined for ordinary blocks
as well as for the blocks belonging to paired cores. -/

namespace MultiTotal.Inputs

open Finset Graph TotalColoring.Host Prepare
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (N : ℕ)

def left (i : C.K) := padSide (padMap B N) (i,true)

def right (i : C.K) := padSide (padMap B N) (i,false)

def weight (C : Grouping P J) (G : Graph V E) (d : ℕ) (i : C.K) : ℝ :=
  (G.partLoad C.pads i : ℝ) / (d:ℝ)^2

theorem left_sub (i : C.K) : left B N i ⊆ padSet (padMap B N) i :=
  padSide_sub (padMap B N) (i,true)

theorem right_sub (i : C.K) : right B N i ⊆ padSet (padMap B N) i :=
  padSide_sub (padMap B N) (i,false)

theorem union_eq [DecidableEq (B.Point (C.Aux G N d))] (i : C.K) :
    left B N i ∪ right B N i = padSet (padMap B N) i := by
  refine Subset.antisymm (union_subset (left_sub B N i) (right_sub B N i)) ?_
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_map.mp hx
  rcases u with u | v
  · exact mem_union_left _ (mem_map.mpr ⟨.inl u, mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩)
  · exact mem_union_right _ (mem_map.mpr ⟨.inr v, mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩)

theorem sepL : Pairwise fun i j => Disjoint (left B N i) (left B N j) := by
  intro i j h
  exact Stage.padSides_disjoint _ (padMap_separate B N)
    (show (i,true) ≠ (j,true) from fun e => h (congrArg Prod.fst e))

theorem sepZ : Pairwise fun i j => Disjoint (right B N i) (right B N j) := by
  intro i j h
  exact Stage.padSides_disjoint _ (padMap_separate B N)
    (show (i,false) ≠ (j,false) from fun e => h (congrArg Prod.fst e))

theorem sep (i j : C.K) : Disjoint (left B N i) (right B N j) :=
  Stage.padSides_disjoint _ (padMap_separate B N) (show (i,true) ≠ (j,false) by simp)

theorem left_pad [Fintype J] (i : C.K) : left B N i ⊆ B.pad (C.Aux G N d) := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_map.mp (left_sub B N i hx)
  exact padMap_mem B N i u

theorem right_pad [Fintype J] (i : C.K) : right B N i ⊆ B.pad (C.Aux G N d) := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_map.mp (right_sub B N i hx)
  exact padMap_mem B N i u

end
end MultiTotal.Inputs
