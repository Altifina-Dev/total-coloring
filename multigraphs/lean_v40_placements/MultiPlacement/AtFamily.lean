import MultiPlacement.Local
import MultiContacts.Selected
import MultiContacts.Paired

/-! Obtain plans for the very same family where the virtual
edges at the selected ordinary cores have been discarded. -/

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

set_option maxHeartbeats 550000 in
theorem selected_plan (sc : Attach.Scale p d θ₂ γ η) (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (l : K) (i : I) (atPart : W l = (P.part i ∪ P.part (P.opposite i)).map v)
    (geo : G.SmallBounds P small d θ η) (size : 2*θ*d ≤ (p:ℝ)/200) (sm : small i)
    (bal : Balance P M D v small p d η) :
    LocalPlan ((M).spanning D) (W l)
      ((P.part i).map v) ((P.part (P.opposite i)).map v) (P.opposite i ≠ i)
      (((P.part i).card:ℤ)-(P.part (P.opposite i)).card) p θ₂ (Side.limit d γ η) := by
  have names := selected_old C G Q W Y₂ pads l i atPart
  rw [atPart]
  refine local_plan M D v sc geo size i sm ?_ ?_ (bal i sm)
  · intro x hx
    refine le_trans (card_le_card ?_) (base_limit C G Q x)
    exact fun e he => (M).mem_star.mpr ⟨names x hx he,((M).mem_star.mp he).2⟩
  · intro fixed
    exact internal_empty C G Q i fixed D (fun x hx => names x (mem_union_left _ hx))

end
end MultiTotal.Placement
