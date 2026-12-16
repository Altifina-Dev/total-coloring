import MultiInputs.PadSize
import MultiInputs.Shore
import MultiInputs.Volume
import MultiIteration.Shores

/-! Only the padding blocks of bipartite cores admit fresh virtual
edges. Each such block meets the size, geometry and volume bounds. -/

namespace MultiTotal.Inputs

open Finset Graph TotalColoring.Host Prepare Division Division.Frame Iteration
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

abbrev Paired (C : Grouping P J) := {i : C.K // C.pads.opposite i ≠ i}

def longSide (B : Packing C G μ d θ) (N : ℕ) (i : Paired C) := left B N i.val
def shortSide (B : Packing C G μ d θ) (N : ℕ) (i : Paired C) := right B N i.val
def pairedWeight (C : Grouping P J) (G : Graph V E) (d : ℕ) (i : Paired C) :=
  weight C G d i.val

variable [Fintype J] {degree : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q degree) p)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

set_option maxHeartbeats 900000 in
include pads in
theorem paired_shores (virt : R.W = G.virt C.pads Q)
    (ready : Ready N d) (bounds : G.PadBounds P N d) (reg : ∀ x, G.deg x = d)
    (cap : ∀ i, pairedWeight C G d i ≤ 1) :
    Shores R.frame (longSide B N) (shortSide B N) (pairedWeight C G d) N := by
  refine ⟨fun i => left_pad B N i.val,fun i => right_pad B N i.val,?_,?_,
    fun i j => sep B N i.val j.val,fun i => size B N ready bounds i.val,
    fun i => high B N ready bounds i.val,fun i => order B N ready bounds i.val,
    fun i => offset B N ready bounds reg i.val,fun i => nonneg C G d i.val,
    cap,fun i => opp R virt pads i.val,?_,fun i => cross R pads i.val,
    fun i => simple R pads i.val⟩
  · exact fun _ _ ne => sepL B N (fun e => ne (Subtype.ext e))
  · exact fun _ _ ne => sepZ B N (fun e => ne (Subtype.ext e))
  · intro i
    unfold longSide shortSide
    rw [union_eq]
    exact volume R virt ready.pos reg i.val i.property

end
end MultiTotal.Inputs
