import MultiInputs.Pad

/-! Projection is injective on each shore, so the two cardinalities
and the load used to bound their difference are unchanged. -/

namespace MultiTotal.Inputs

open Finset Graph TotalColoring.Host Prepare
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (N : ℕ)

theorem left_card (r : Ready N d) (bounds : G.PadBounds P N d) (i : C.K) :
    (left B N i).card = 1000*N*d :=
  (Stage.side_sizes (padMap B N) i).1.trans
    (G.padLong_size C.pads r (G.padBounds_subParts P C.K C.opp bounds) i)

theorem right_card (i : C.K) :
    (right B N i).card = 1000*N*d - G.padOffset C.pads d i :=
  (Stage.side_sizes (padMap B N) i).2.trans (Fintype.card_fin _)

theorem size (r : Ready N d) (bounds : G.PadBounds P N d) (i : C.K) :
    900*N*d ≤ (right B N i).card := by
  have eq : (right B N i).card = (padSide (G.padEmbed C.pads N d) (i,false)).card :=
    (Stage.side_sizes (padMap B N) i).2.trans
      (Stage.side_sizes (G.padEmbed C.pads N d) i).2.symm
  rw [eq]
  exact Stage.pad_short_size G C.pads r (G.padBounds_subParts P C.K C.opp bounds) i

theorem high (r : Ready N d) (bounds : G.PadBounds P N d) (i : C.K) :
    (left B N i).card ≤ 1001*(N*d) := by
  rw [left_card B N r bounds i, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem order (r : Ready N d) (bounds : G.PadBounds P N d) (i : C.K) :
    (right B N i).card ≤ (left B N i).card := by
  rw [left_card B N r bounds i, right_card]
  exact Nat.sub_le _ _

theorem offset (r : Ready N d) (bounds : G.PadBounds P N d)
    (reg : ∀ x, G.deg x = d) (i : C.K) :
    ((left B N i).card:ℝ) - (right B N i).card ≤ weight C G d i * d + 2 := by
  have pos := r.pos
  have load : (G.partLoad C.pads i:ℝ) ≤ weight C G d i * d^2 :=
    (div_mul_cancel₀ _ (by positivity : (d:ℝ)^2 ≠ 0)).symm.le
  rw [left_card B N r bounds i, right_card]
  refine le_trans ?_ (Stage.offset_bound reg pos i load)
  rw [sub_le_iff_le_add]
  exact_mod_cast (show 1000*N*d ≤ G.padOffset C.pads d i +
    (1000*N*d - G.padOffset C.pads d i) by omega)

omit [Fintype V] [DecidableEq V] in
theorem nonneg (C : Grouping P J) (G : Graph V E) (d : ℕ) (i : C.K) :
    0 ≤ weight C G d i := by
  unfold weight
  positivity

omit [Fintype V] [DecidableEq V] in
theorem small (C : Grouping P J) (G : Graph V E) (dp : 0 < d) (i : C.K)
    (load : (G.partLoad P i.val:ℝ) ≤ (d:ℝ)^2) : weight C G d i ≤ 1 := by
  unfold weight
  rw [Grouping.pads,G.partLoad_subParts]
  exact (div_le_one (by positivity : (0:ℝ) < (d:ℝ)^2)).mpr load

end
end MultiTotal.Inputs
