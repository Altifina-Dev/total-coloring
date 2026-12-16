import MultiPhysical.Projected
import MultiPhysical.NearFor

/-! The matching family before recoloring, with the pointwise,
neighborhood, ordinary block and additional tests on one graph. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs Restriction Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p t : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

variable [Fintype J] {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    {O : Finset ↥(G.activePad P C.K C.opp Q)}
    {γ b η ε u l a L : ℝ}

local notation "S" => live C G N d
local notation "f" => (fun x : ↥(vertices C G N d) => B.project (Subtype.val x))
local notation "H" => Support.graph (C.support G Q reg) B
local notation "K" => ground C G Q
local notation "T" => vertices C G N d
local notation "R₀" => reserved C G Q O
local notation "G₀" => expanded C G Q

variable {M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin t → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}
    {X : Finset (Finset (B.Point (C.Aux G N d)))}
    (h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      X R.neighborhoods O N γ η b M D F)

local notation "Y" => coloring h.family (K)

include pads in
set_option maxHeartbeats 1350000 in
theorem beginning {I₀ : Type} [Fintype I₀] (e : ↥T → Option I₀)
    (chosen : tests S f e ⊆ X)
    (bound : ∀ i, (((S).filter fun x => e x = some i).card:ℝ) ≤ a)
    (cap : 4*a+Stage.allowance d ≤ L)
    {P₀ : PairedParts (B.Point (C.Aux G N d))} (pair : Pairs B (C.Aux G N d) P₀) :
    Start (G₀) (R₀) S f (surviving M D (K)) (embed (activeGraph C G Q) (T) E h.family)
      (H) (Y) P₀ (sides B N) e d N u γ L := by
  have links (x) (y) (_ : y ∈ S) :
      ((R₀) ∩ (G₀).bundle x y).Nonempty → ((H).view univ).Adj (f x) (f y) :=
    reserve_contact G (activeGraph C G Q) (T) (orig C G N d) (H) B.project
      (fun _ => rfl) (fun _ => rfl) O x y
  have sub := live_regular R
  have eq := live_count R pads h
  constructor
  · exact lift_names h.family (activeGraph C G Q) (T) G (orig C G N d) B.project
      (fun _ => rfl) (fun _ => rfl)
  · exact iso B N
  · intro x hx
    apply stays_actual h.family (K) (f x)
    simpa only [Setup.regularSet,mem_union] using sub (mem_image_of_mem f hx)
  · exact avoids (activeGraph C G Q) (T) E h.family
  · exact adj («f» := f) (J := H) («G₀» := G₀) («R₀» := R₀) (live := S) (sides B N) links
  · exact pair.live_out
  · exact sides_sub B N
  · exact host R sub
  · exact sides_disjoint B N
  · exact side_count R pads h
  · exact near_for (inst := (inferInstance : DecidableEq (B.Point (C.Aux G N d)))) R h (a := fun x => ((Y).freeCount x:ℝ)) sub eq
  · exact old_for (inst := (inferInstance : DecidableEq (B.Point (C.Aux G N d)))) (u := u) («G₀» := G₀) («R₀» := R₀) (a := fun x => ((Y).freeCount x:ℝ))
      («f» := f) (live := S) R h (projected_inj B N) eq sub links
  · exact few_count R pads h
  · exact rare_count R pads h e chosen bound cap

end
end MultiTotal.Physical
