import MultiPhysical.Inside
import MultiFactors.NumbersScale

/-! The representative count, parity, and signed offset used by the
ordinary and paired estimates. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ b η : ℝ} {C : Grouping P J} (B : Packing C G μ d θ)
    (U : Type) (i : J)

theorem shore_cap (mp : 1 ≤ μ) (dp : 0 < d)
    (tp : 0 < θ) (tl : θ ≤ 1) (ep : 0 < η) (el : η ≤ 1)
    (cap : Grouping.weight (P := P) G (C.body i) ≤ 2*η*d^2) (large : 1 ≤ Real.sqrt η*d)
    (room : 10^5*(μ:ℝ)*Real.sqrt η/θ ≤ b) (w : Bool) :
    ((B.shore U i w).card:ℝ) ≤ b*d := by
  have num := Division.numberBound_scale μ d _ θ η mp dp tp tl ep el cap large
  refine le_trans ?_ (((B.label i).size.trans num).trans
    (mul_le_mul_of_nonneg_right room (Nat.cast_nonneg _)))
  rw [B.card_shore,Nat.cast_le]
  cases w
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _

theorem shore_sep : Disjoint (B.shore U i true) (B.shore U i false) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  exact Bool.noConfusion (((B.mem_shore i true x).mp hx).2.symm.trans
    ((B.mem_shore i false x).mp hy).2)

theorem shore_parity (fixed : P.opposite (C.head i) = C.head i) :
    (B.shore U i true).card % 2 = (C.L i).card % 2 := by
  have emp : C.R i = ∅ := by simp [Grouping.R,fixed]
  simpa only [B.card_shore,ite_true,emp,(B.label i).ordinary emp,add_zero,union_empty]
    using (B.label i).parity

theorem shore_offset (ne : (B.shore U i false).Nonempty) :
    (C.L i).card + (B.shore U i false).card =
      (B.shore U i true).card + (C.R i).card := by
  rw [← card_pos,B.card_shore] at ne
  rw [B.card_shore,B.card_shore]
  have eq := ((B.label i).paired (Nat.ne_of_gt ne)).2.2
  exact (Nat.add_comm _ _).trans eq.symm

end
end MultiTotal.Physical
