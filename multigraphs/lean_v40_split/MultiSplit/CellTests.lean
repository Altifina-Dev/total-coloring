import MultiTotalNext.RoundOrient
import Mathlib.Tactic.DeriveFintype

/-!
# Cell counts in Lemma 14.2(3)

The first five tests start at a regular vertex. They count edges to
all representatives, to the representatives of a core or a shore,
to an individual representative, and to a whole cell. The remaining
two count a cell cut and the edges joining two distinct cells.
Each count omits artificial edges and uses the original edge names.
-/

namespace MultiTotal.Division

open Finset
open scoped Classical
noncomputable section

inductive CellTest (V J : Type)
  | reps (x : V)
  | group (x : V) (i : J)
  | shore (x : V) (i : J) (b : Bool)
  | single (x y : V)
  | into (x : V) (i : J)
  | cut (i : J)
  | between (i j : J)
  deriving DecidableEq, Fintype

variable {V E J : Type} (G : Graph V E) (X W : Finset V)
    (cell : V → Option J) (side : V → Bool) (realEdge : E → Prop)

def CellTest.forward (t : CellTest V J) (x y : V) : Prop :=
  match t with
  | .reps z => x = z ∧ (x ∈ X ∨ x ∈ W) ∧ y ∉ X ∧ y ∉ W
  | .group z i => x = z ∧ (x ∈ X ∨ x ∈ W) ∧ y ∉ X ∧ y ∉ W ∧ cell y = some i
  | .shore z i b =>
    x = z ∧ (x ∈ X ∨ x ∈ W) ∧ y ∉ X ∧ y ∉ W ∧ cell y = some i ∧ side y = b
  | .single z w => x = z ∧ (x ∈ X ∨ x ∈ W) ∧ y ∉ X ∧ y ∉ W ∧ y = w
  | .into z i => x = z ∧ (x ∈ X ∨ x ∈ W) ∧ cell y = some i
  | .cut i => cell x = some i ∧ cell y ≠ some i
  | .between i j => i ≠ j ∧ cell x = some i ∧ cell y = some j

def cellMatch (t : CellTest V J) (e : E) : Prop :=
  realEdge e ∧ (t.forward X W cell side (G.a e) (G.b e) ∨
    t.forward X W cell side (G.b e) (G.a e))

def cellWeight (t : CellTest V J) (e : E) : ℝ :=
  if cellMatch G X W cell side realEdge t e then 1 else 0

theorem cell_count (A : Finset E) (t : CellTest V J) :
    (∑ e ∈ A, cellWeight G X W cell side realEdge t e) =
      ((A.filter (cellMatch G X W cell side realEdge t)).card:ℝ) := by
  rw [card_filter,Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  unfold cellWeight
  by_cases h : cellMatch G X W cell side realEdge t e <;> simp [h]

theorem cell_zero (outside : ∀ x, cell x = none ↔ x ∈ X)
    (e : E) (inside : G.a e ∈ X ∧ G.b e ∈ X) (t : CellTest V J) :
    cellWeight G X W cell side realEdge t e = 0 := by
  apply ite_eq_right
  cases t <;> simp [cellMatch,CellTest.forward,inside.1,inside.2,
    (outside _).mpr inside.1,(outside _).mpr inside.2]

theorem cell_join {x y : V} {e : E} (join : G.Joins e x y) (real : realEdge e)
    (t : CellTest V J) : cellMatch G X W cell side realEdge t e ↔
      t.forward X W cell side x y ∨ t.forward X W cell side y x := by
  rw [cellMatch,and_iff_right real]
  rcases join with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
  exact or_comm

end
end MultiTotal.Division
