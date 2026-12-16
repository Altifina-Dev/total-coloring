import MultiResidual.VirtualPaired
import MultiResidual.Changes
import MultiResidual.Allowed

/-! A regular original vertex in a paired core loses only
the virtual incidences and the reserve used in the two switches. -/

namespace MultiTotal.Residual

open Finset Graph TotalColoring.Host Physical Inputs Prepare
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J]

variable {Q : G.PadGraphs C.pads N d} {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "H" => Support.graph (C.support G Q reg) B

local notation "G₀" => expanded C G Q
local notation "T" => vertices C G N d
local notation "K" => ground C G Q

variable [DecidableEq E] {r : ℕ}

set_option maxHeartbeats 1800000 in
theorem trace_paired (virt : R.W = G.virt C.pads Q)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    {Y₁ Y₂ : Fin r → Finset (↥K ⊕ E)}
    (i : C.K) (pair : C.pads.opposite i ≠ i) (x : V) (hx : x ∈ P.part i.val)
    (used : (((G₀).star (reserved C G Q O ∩ (univ.biUnion Y₁ ∪ univ.biUnion Y₂))
      (orig C G N d x)).card:ℝ) ≤ 2*(d:ℝ)^((7:ℝ)/8)) :
    (((H).star O (B.project (.inl x))).card:ℝ) ≤
      ((G₀).star (reserved C G Q O ∩ left C G Q Y₂) (orig C G N d x)).card +
      (((H).star (O ∩ R.frame.virtual) (B.project (.inl x))).card:ℝ) + 2*(d:ℝ)^((7:ℝ)/8) := by
  have split := star_split (H) O R.frame.virtual (B.project (.inl x))
  rw [paired_nonvirtual R virt pads O i pair x hx] at split
  have sub : reserved C G Q O ⊆ reserved C G Q univ :=
    select_mono (activeGraph C G Q) (T) (subset_univ O)
  have pay := reserve_cost (G₀) (O := univ) sub (orig C G N d x) used
  rw [inter_univ] at pay
  unfold left
  linarith only [split,pay]

end
end MultiTotal.Residual
