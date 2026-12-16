import MultiPhysical.Grouped
import MultiPhysical.Ordinary
import MultiPhysical.GroupPart
import MultiPhysical.Layout
import MultiPhysical.PairedLoad
import MultiPhysical.UseCounts

/-! The numerical hypotheses on the initial coloring at every core
and part now follow from the response to the tests. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs Restriction Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p t : ℕ} {θ : ℝ} {C : Grouping P J}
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

set_option maxHeartbeats 2100000 in
include pads in
theorem counts (ne : ∀ i, (P.part i).Nonempty)
    (virt : R.W = G.virt C.pads Q) (bounds : G.PadBounds P N d) (ready : Ready N d)
    (regularity : ∀ x, G.deg x = d)
    (boundary : Accounting.Boundary C G Q M γ η)
    (g : Accounting.Grouped B (C.support G Q reg) M D F b)
    (limit : ∀ i w, ((B.shore (C.Aux G N d) i w).card:ℝ) ≤ b*d)
    (small : ∀ i, C.pads.opposite i ≠ i → Inputs.weight C G d i ≤ η)
    {P₀ : PairedParts (B.Point (C.Aux G N d))} (pair : Pairs B (C.Aux G N d) P₀) :
    UseCounts f (surviving M D (K)) (embed (activeGraph C G Q) (T) E h.family)
      (Y) P₀ (sides B N) (A C G N d) (Physical.B C G N d) (layout B Q) γ η b d := by
  constructor
  · rintro (j | i) empty
    · apply single R h g limit j
      by_contra diff
      have right : (C.R j).Nonempty := by
        rw [Grouping.R,ite_eq_right diff]
        exact ne _
      have hh : ((C.R j).map (orig C G N d)).Nonempty := right.map
      exact hh.ne_empty empty
    · have hh : ((P.part (P.opposite i.val.val)).map (orig C G N d)).Nonempty :=
        (ne _).map
      exact (hh.ne_empty empty).elim
  · rintro (j | i) mem
    · apply paired R h g limit pair j
      intro fixed
      have emp : C.R j = ∅ := by simp [Grouping.R,fixed]
      apply mem.ne_empty
      change (C.R j).map _ = _
      rw [emp,map_empty]
    · exact paired_load R h boundary ready.pos pads P₀ pair small i
  · rintro (⟨j,w⟩ | i)
    · exact group_part R h P₀ j w
    · exact ungrouped_part R h i pads virt bounds ready regularity boundary P₀ pair

end
end MultiTotal.Physical
