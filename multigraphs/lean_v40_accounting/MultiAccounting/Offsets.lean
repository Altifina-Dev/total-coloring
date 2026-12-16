import MultiInputs.PadSize
import MultiMain.OffsetTally

/-! The long and short shore sizes do not change under projection.
The offset difference is the difference of the original part sizes. -/

namespace MultiTotal.Accounting

open Finset Graph TotalColoring.Host Inputs Prepare
open scoped Classical

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (N : ℕ)

theorem shore_offset (r : Ready N d) (bounds : G.PadBounds P N d) (i : C.K) :
    ((left B N i).card:ℝ)-(right B N i).card = G.padOffset C.pads d i := by
  obtain ⟨hl,hr⟩ := Stage.side_sizes (padMap B N) i
  obtain ⟨yl,yr⟩ := Stage.side_sizes (G.padEmbed C.pads N d) i
  have eq := Stage.offset_sides G C.pads r (G.padBounds_subParts P C.K C.opp bounds) i
  rw [yl,yr] at eq
  unfold left right
  rw [hl,hr,eq,Nat.cast_add,add_sub_cancel_left]

omit [DecidableEq V] [Fintype V] in
theorem offset_gap (C : Grouping P J) (G : Graph V E) (reg : ∀ x, G.deg x = d)
    (dp : 0 < d) (i : C.K) :
    (G.padOffset C.pads d i:ℝ)-G.padOffset C.pads d (C.pads.opposite i) =
      ((P.part i.val).card:ℝ)-(P.part (P.opposite i.val)).card :=
  Stage.offset_difference G C.pads reg dp i

omit [DecidableEq V] [Fintype V] in
theorem peer_ne {i : C.K} (h : C.pads.opposite i ≠ i) :
    C.pads.opposite (C.pads.opposite i) ≠ C.pads.opposite i :=
  fun eq => h (C.pads.inv i |>.symm.trans eq |>.symm)

end MultiTotal.Accounting
