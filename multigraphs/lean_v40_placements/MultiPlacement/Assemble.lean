import MultiPlacement.AtFamily
import MultiPlacement.Project
import MultiPlacement.Recover
import MultiContacts.Choice

/-! Color the graph on the surviving original edge names,
retaining the placement of the two sides. -/

namespace MultiTotal.Placement

open Contacts
open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J K : Type} {P : Parts I V} [Fintype V] [Fintype E]
    [DecidableEq V] (C : Grouping P J) (G : Graph V E) {N d r : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "T" => vertices C G N d
local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "O" => reserved C G Q (base C G Q)

variable (W : K → Finset ↥(vertices C G N d))
    [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E))

local notation "D" => discard C G Q W Y₂


variable {p : ℕ} {θ η θ₂ γ : ℝ} {small : I → Prop}

variable {k μ n : ℕ} {g t : ℝ} [DecidableRel G.underlying.Adj] [Fintype K]
    {i : K → I}

local notation "L" => Residual.left C G Q Y₂

set_option maxHeartbeats 850000 in
theorem layout (fam : Family G P v t small d θ W i)
    (sc : Attach.Scale p d θ₂ γ η) (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (geo : G.SmallBounds P small d θ η) (size : 2*θ*d ≤ (p:ℝ)/200)
    (before : ∃ (U : Finset ↥T) (A : Finset ↥D),
      Replacement.Before ((M).spanning D) U A W p d μ k n g θ₂ θ γ)
    (bal : Balance P M D v small p d η) :
    Colored (G.spanning (names C G Q L))
      (fun l => P.part (i l) ∪ P.part (P.opposite (i l)))
      (fun l => P.part (i l)) (fun l => P.part (P.opposite (i l)))
      (fun l => P.opposite (i l) ≠ i l)
      (fun l => ((P.part (i l)).card:ℤ)-(P.part (P.opposite (i l))).card)
      p θ₂ (Side.limit d γ η) := by
  obtain ⟨U,A,bef⟩ := before
  let S := fun l => P.part (i l) ∪ P.part (P.opposite (i l))
  obtain ⟨h,full⟩ := project C G Q L D S (discard_sub C G Q W Y₂)
    (fun _ he hy => discard_original C G Q W Y₂ (mem_inter.mpr ⟨he,hy⟩))
    (fun l => selected_old C G Q W Y₂ pads l (i l) (fam.part l))
  refine projected h S _ _ _ _ full ?_
  rw [show (fun l => (S l).map v) = W from (funext fam.part).symm]
  refine color bef ?_ (fun l => selected_plan C G Q W Y₂ sc pads l (i l) (fam.part l)
    geo size (fam.picked l).1 bal)
  intro l _
  rw [fam.part,map_union]

end
end MultiTotal.Placement
