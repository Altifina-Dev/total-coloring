import MultiResidual.Allowed
import MultiResidual.Charge
import MultiRows.Regular

/-! At a live vertex all initial reserve incidences survive expansion.
Only those used in the early color classes are absent from the late
graph. The same count applies to any subset of the reserve. -/

namespace MultiTotal.Residual

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N r : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    (O : Finset ↥(G.activePad P C.K C.opp Q))
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

local notation "H" => Support.graph (C.support G Q reg) B
local notation "T" => vertices C G N d
local notation "M" => expanded C G Q
local notation "R" => reserved C G Q

include pads

theorem trace_live_eq (Y₂ : Fin r → Finset (M).EdgeType) (v : ↥T) (hv : v ∈ live C G N d) :
    (((H).star O (B.project v.val)).card:ℝ) =
      ((M).star (R O ∩ left C G Q Y₂) v).card +
        (((M).star (R O ∩ univ.biUnion Y₂) v).card:ℝ) := by
  have sub : R O ⊆ R univ :=
    select_mono (activeGraph C G Q) (T) (subset_univ O)
  have eq : R O ∩ left C G Q Y₂ = R O \ univ.biUnion Y₂ := by
    ext e
    rw [left,mem_inter,mem_sdiff,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  rw [← Rows.star_live B Q reg O pads v hv,eq,star_split]

variable {Y Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}

set_option maxHeartbeats 1500000 in
theorem trace_live_sub {U : Finset ↥(G.activePad P C.K C.opp Q)} (sub : U ⊆ O)
    (v : ↥T) (hv : v ∈ live C G N d)
    (loss : (((M).star (R O ∩ (univ.biUnion Y ∪ univ.biUnion Y₂)) v).card:ℝ) ≤
      2*(d:ℝ)^((7:ℝ)/8)) :
    (((H).star U (B.project v.val)).card:ℝ) ≤
      ((M).star (R U ∩ left C G Q Y₂) v).card + 2*(d:ℝ)^((7:ℝ)/8) := by
  rw [trace_live_eq B Q reg U pads Y₂ v hv]
  refine add_le_add le_rfl (le_trans (Nat.cast_le.mpr (card_le_card ?_)) loss)
  exact filter_subset_filter _ (inter_subset_inter
    (select_mono (activeGraph C G Q) (T) sub) subset_union_right)

set_option maxHeartbeats 1500000 in
theorem trace_live (v : ↥T) (hv : v ∈ live C G N d)
    (loss : (((M).star (R O ∩ (univ.biUnion Y ∪ univ.biUnion Y₂)) v).card:ℝ) ≤
      2*(d:ℝ)^((7:ℝ)/8)) :
    (((H).star O (B.project v.val)).card:ℝ) ≤
      ((M).star (R O ∩ left C G Q Y₂) v).card + 2*(d:ℝ)^((7:ℝ)/8) :=
  trace_live_sub B Q reg O pads (Subset.refl _) v hv loss

end
end MultiTotal.Residual
