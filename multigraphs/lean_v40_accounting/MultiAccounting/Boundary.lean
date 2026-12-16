import MultiAccounting.Offsets
import MultiAccounting.SplitHits
import MultiAccounting.Cancel
import MultiPrepare.Sites
import MultiInputs.Weights
import MultiInputs.Estimates
import MultiRestriction.PadCosts

/-! The two bounds of Proposition 14.3(5) on original edge names.
Subtracting the two identities removes the auxiliary ports exactly. -/

namespace MultiTotal.Accounting

open Finset Graph TotalColoring.Host Inputs Restriction Division Division.Frame
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p t : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

variable [Fintype J] {degree : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q degree) p)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    {M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin t → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}
    {O : Finset ↥(G.activePad P C.K C.opp Q)}
    {X : Finset (Finset (B.Point (C.Aux G N d)))} {δ η b : ℝ}

structure Boundary (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d)
    (M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)) (δ η : ℝ) : Prop where
  total : ∀ i, |boundaryHits C G Q M i - t*Inputs.weight C G d i*d| ≤ (2300+8200/δ)*d
  signed : ∀ i, C.pads.opposite i ≠ i →
    |boundaryHits C G Q M i - boundaryHits C G Q M (C.pads.opposite i) -
      t*(((P.part i.val).card:ℝ)-(P.part (P.opposite i.val)).card)| ≤
        4*η*d/δ+4*(d:ℝ)^((4:ℝ)/5)

set_option maxHeartbeats 1500000 in
include pads in
theorem boundary (virt : R.W = G.virt C.pads Q) (h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      X R.neighborhoods O N δ η b M D F)
    (r : Ready N d) (bounds : G.PadBounds P N d) (reg : ∀ x, G.deg x = d)
    (td : t ≤ d) (pos : 0 < δ) : Boundary C G Q M δ η := by
  have eq (i : C.K) := cancel R pads virt h.family i
  simp only [split_hits R virt M,shore_offset B N r bounds] at eq
  constructor
  · intro i
    obtain ⟨lo,hi⟩ := weight_offset C G r.pos reg i
    exact pad_bound (eq i) (port_nonneg C G Q (lifts M) i)
      (port_le C G Q _ (lifts_disjoint M h.family.disjoint) r.pos i) lo hi
      (misses_nonneg h.family _) (misses_nonneg h.family _) (h.left i) (h.right i)
      (Nat.cast_nonneg _) (Nat.cast_le.mpr td) pos
  · intro i ne
    obtain ⟨_,_,u⟩ := h.results
    exact pad_signed (eq i) (eq (C.pads.opposite i)) (port_opposite C G Q (lifts M) i)
      (offset_gap C G reg r.pos i) (u.side ⟨i,ne⟩) (u.side ⟨_,peer_ne ne⟩)

end
end MultiTotal.Accounting
