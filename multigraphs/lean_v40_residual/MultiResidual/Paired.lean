import MultiResidual.Initial
import MultiResidual.Changes

/-! At an ungrouped bipartite core, lost virtual reserve is
paid for by slack in the late graph, up to the two error terms
from the extraction and the changes in the two switches. -/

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

set_option maxHeartbeats 2400000 in
theorem paired_degree (virt : R.W = G.virt C.pads Q)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    {Y₂ : Fin r → Finset (G₀).EdgeType}
    (sub : ∀ c, Y₂ c ⊆ reserved C G Q univ)
    (sep : Pairwise fun i j => Disjoint (Y₂ i) (Y₂ j))
    (cap : ∀ v, ((univ.filter fun c => (G₀).star (Y₂ c) v ≠ (G₀).star ((A₀) c) v).card:ℝ) ≤
      2*(d:ℝ)^((7:ℝ)/8))
    (pal : r + late = d + 2) (dp : 0 < d)
    (i : C.K) (pair : C.pads.opposite i ≠ i) (x : V) (hx : x ∈ P.part i.val) :
    (((G₀).star (left C G Q Y₂) (orig C G N d x)).card:ℝ) ≤
      (late:ℝ) - 2 - ((H).star (O ∩ R.frame.virtual) (B.project (.inl x))).card +
        4*(d:ℝ)^((7:ℝ)/8) := by
  have named := lift_names h.family (activeGraph C G Q) (T) G (orig C G N d) B.project
    (fun _ => rfl) (fun _ => rfl)
  have change := costs (G₀) sub (named.matching Y) (Expand.separate _ _ Y) sep
    (orig C G N d x) (cap _)
  have start := paired_start R h Y virt pads i pair x hx
  have ex : (d:ℝ)^((4:ℝ)/5) ≤ (d:ℝ)^((7:ℝ)/8) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast dp : (1:ℝ) ≤ d) (by norm_num)
  have size : (r:ℝ) + late = d + (2:ℝ) := by exact_mod_cast pal
  unfold left
  linarith only [change,start,size,ex]

end
end MultiTotal.Residual
