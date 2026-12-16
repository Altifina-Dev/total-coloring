import MultiCopies.Plan
import MultiFactors.Names

/-! Each copied cell has the same shores, assignments and signed
degree count as its original cell. The identity of representative
sets is independent of the current selection of edges. -/

namespace MultiTotal.Layers

open Finset Division
open scoped Classical

variable {V E K F J C : Type} {G : Graph V E} {p : ℕ} [Fintype K]

section Plan

variable (P : Plan G J p) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool)

theorem plan_assigned (k : K) (i : J) :
    Frame.assigned (plan P H real lab) (k,i) = (Frame.assigned P i).map (put k) := by
  ext x
  rcases x with ⟨j,x⟩
  simp only [Frame.assigned, mem_filter, plan_W, plan_cell_some, mem_map_put]
  exact and_left_comm

variable [Fintype V]

theorem plan_part [DecidableEq V] [DecidableEq K] (k : K) (i : J) (b : Bool) :
    Frame.part (plan P H real lab) (k,i) b = (Frame.part P i b).map (put k) := by
  ext x
  rcases x with ⟨j,x⟩
  simp only [Frame.part, mem_filter, mem_univ, true_and, plan_W, plan_cell_some, mem_map_put]
  change x ∉ P.W ∧ (j = k ∧ P.cell x = some i) ∧ P.side x = b ↔ _
  tauto

theorem plan_signed (A : Finset E) (k : K) (i : J) :
    (plan P H real lab).signed (copies K F A) (k,i) = P.signed A i := by
  rw [Frame.signed_eq, Frame.signed_eq, plan_part, plan_part, sum_map, sum_map]
  simp only [put_apply, star_copies, card_map]

end Plan

variable [Fintype V] [DecidableEq V] [DecidableEq K]
    {P : Plan G J p} (T : Frame P C) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool) (virt : Finset F)

theorem frame_B' (A : Finset E) (U : Finset ((K × E) ⊕ F)) (d : ℕ) (k : K) (i : J) :
    ((frame T H real lab virt).layer U d).B (k,i) = ((T.layer A d).B i).map (put k) := by
  change Frame.part (plan P H real lab) (k,i) true ∪ Frame.part (plan P H real lab) (k,i) false =
    (Frame.part P i true ∪ Frame.part P i false).map (put k)
  rw [plan_part, plan_part, map_union]

theorem frame_B (A : Finset E) (d : ℕ) (k : K) (i : J) :
    ((frame T H real lab virt).layer (copies K F A) d).B (k,i) = ((T.layer A d).B i).map (put k) :=
  frame_B' T H real lab virt A _ d k i

end MultiTotal.Layers
