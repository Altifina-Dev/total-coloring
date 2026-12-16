import MultiResidual.VirtualPaired
import MultiResidual.Charge
import MultiResidual.Old
import MultiRows.Paired

/-! Charge the deleted reserve on a paired part against the
nonvirtual incidences already covered by the balanced classes. -/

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

variable [DecidableEq E] {r late : ℕ} {η b δ : ℝ} {I₁ I₂ : Type}
    {L Z : I₁ → Finset (B.Point (C.Aux G N d))}
    {Y₀ R₀ : I₂ → Finset (B.Point (C.Aux G N d))}
    {X U : Finset (Finset (B.Point (C.Aux G N d)))}
    {M : Fin r → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin r → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}
    (h : Estimates R.frame L Z Y₀ R₀ X U O N δ η b M D F)
    (Y : (unionGraph h.family (ground C G Q)).Painting (Fin r))

local notation "A₀" => Expand.classes (surviving M D (K)) (embed (activeGraph C G Q) (T) E h.family) Y

set_option maxHeartbeats 1600000 in
theorem paired_start (virt : R.W = G.virt C.pads Q)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (i : C.K) (pair : C.pads.opposite i ≠ i) (x : V) (hx : x ∈ P.part i.val) :
    (r:ℝ) + ((H).star (O ∩ R.frame.virtual) (B.project (.inl x))).card +
      ((G₀).star (reserved C G Q univ) (orig C G N d x)).card ≤
    ((G₀).star (univ.biUnion (A₀)) (orig C G N d x)).card +
      (d:ℝ) + 2*(d:ℝ)^((4:ℝ)/5) := by
  have pad : B.project (.inl x) ∈ R.frame.pad :=
    padMap_mem B N i (.inl (.inl ⟨x,hx⟩))
  have before := charge h _ (mem_union_left _ (R.pad_sub pad))
  have full := congrArg (Nat.cast : ℕ → ℝ) (virtual_degree R virt i x hx)
  rw [Nat.cast_add,← Rows.paired_degree B Q reg pads i pair x hx] at full
  rw [paired_nonvirtual R virt pads _ i pair x hx] at before
  rw [old_union h.family (activeGraph C G Q) (T) E Y]
  change _ ≤ (((G₀).star (reserved C G Q (univ.biUnion M)) _).card:ℝ) + _ + _
  change (r:ℝ) + _ ≤ _ + _ + 2*(d:ℝ)^((4:ℝ)/5) at before
  linarith only [before,full]

end
end MultiTotal.Residual
