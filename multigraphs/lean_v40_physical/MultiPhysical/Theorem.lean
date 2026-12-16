import MultiPhysical.Choice
import MultiPhysical.Counts
import MultiPhysical.Restore

/-! The initial painting for Proposition 14.7. The estimates on
live vertices, the mixed cores and all parts hold simultaneously.
The proof keeps the auxiliary matchings and their virtual budgets
available for the last stages. -/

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

open Accounting

set_option maxHeartbeats 1800000 in
include pads in
theorem Chosen.initial {e : ↥T → Option (Core C)} (chosen : Chosen R O t γ η b u L e)
    (ne : ∀ i, (P.part i).Nonempty)
    (virt : R.W = G.virt C.pads Q) (bounds : G.PadBounds P N d) (ready : Ready N d)
    (regularity : ∀ x, G.deg x = d)
    (limit : ∀ i w, ((B.shore (C.Aux G N d) i w).card:ℝ) ≤ b*d)
    (small : ∀ i, C.pads.opposite i ≠ i → Inputs.weight C G d i ≤ η) :
  ∃ (M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)), ∃ D F,
    ∃ h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      (tests S f e) R.neighborhoods O N γ η b M D F,
    Boundary C G Q M γ η ∧ Grouped B (C.support G Q reg) M D F b ∧
    ∃ P₀, Pairs B (C.Aux G N d) P₀ ∧
      Start (G₀) (R₀) S f (surviving M D (K)) (embed (activeGraph C G Q) (T) E h.family)
        (H) (coloring h.family (K)) P₀ (sides B N) e d N u γ L ∧
      UseCounts f (surviving M D (K)) (embed (activeGraph C G Q) (T) E h.family)
        (coloring h.family (K)) P₀ (sides B N) (A C G N d) (Physical.B C G N d)
        (layout B Q) γ η b d := by
  obtain ⟨M,D,F,h,bnd,g,P₀,pair,start⟩ := chosen
  refine ⟨M,D,F,h,bnd,g,P₀,pair,start,?_⟩
  exact counts R pads h ne virt bounds ready regularity bnd g limit small pair

end
end MultiTotal.Physical
