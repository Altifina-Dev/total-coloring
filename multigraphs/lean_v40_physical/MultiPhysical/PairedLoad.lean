import MultiPhysical.Small

/-! Only paired parts need the small boundary load in this estimate.
Ordinary ungrouped parts can have larger loads. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs Restriction
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p t : ℕ} {θ δ η b : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}
    [Fintype J] {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p)
    {X : Finset (Finset (B.Point (C.Aux G N d)))} {O : Finset ↥(G.activePad P C.K C.opp Q)}
    {M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin t → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}
    (h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      X R.neighborhoods O N δ η b M D F)

local notation "L" => original B (C.Aux G N d)
local notation "K" => ground C G Q
local notation "Y" => coloring h.family K

set_option maxHeartbeats 2200000 in
theorem paired_load (boundary : Accounting.Boundary C G Q M δ η) (dp : 0 < d)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (P₀ : PairedParts (B.Point (C.Aux G N d))) (pair : Pairs B (C.Aux G N d) P₀)
    (small : ∀ i, C.pads.opposite i ≠ i → Inputs.weight C G d i ≤ η) (i : Rep C) :
    Expand.Bipartite (unionGraph h.family K) (fun x : ↥(vertices C G N d) => B.project x.val)
      (surviving M D K) Y P₀ (A C G N d (.inr i)) (Physical.B C G N d (.inr i))
        false δ η b d := by
  let j := C.pads.opposite i.val
  have ne : j ≠ i.val := fun eq => i.paired (congrArg Subtype.val eq)
  have opp : C.pads.opposite j ≠ j := fun eq => ne (C.pads.inv.injective eq)
  obtain ⟨mem,mate⟩ := pair.ungrouped i.val i.paired
  have right := (pair.ungrouped j (fun eq => opp (Subtype.ext eq))).1
  refine ⟨L i.val.val,L j.val,?_,?_,?_,mem,mate,ungrouped_private R h i.val j,
    original_disjoint B _ i.val j ne.symm,?_⟩
  · intro x
    exact (mem_A C G N d (.inr i) x).trans (mem_original B _ i.val x.val).symm
  · intro x
    exact (mem_B C G N d (.inr i) x).trans (mem_original B _ j x.val).symm
  · rw [A,Physical.B,card_map,card_map,original_card B _ i.val,original_card B _ j]
    rfl
  · refine ⟨?_,right,(coverage_le R h dp pads i.val ne).trans
      (mul_le_mul_of_nonneg_right (small i.val ne) (sq_nonneg _)),
      (coverage_le R h dp pads j opp).trans (mul_le_mul_of_nonneg_right (small j opp) (sq_nonneg _))⟩
    simp only [GroupBalance.score,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,coverage_eq R h pads i.val ne,coverage_eq R h pads j opp,
      original_card B _ i.val,original_card B _ j]
    rw [← mul_sub]
    exact boundary.signed i.val ne

end
end MultiTotal.Physical
