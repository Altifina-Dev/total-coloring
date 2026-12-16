import MultiGrouped.Degree
import MultiGrouped.Block

/-! The projection preserves both loads separately. In particular
the signed count is exactly the original signed count, even when some
representatives have empty preimage. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

namespace Support

variable (S : Support C G H A d) (B : Packing C G μ d θ) [Fintype V] [Fintype U]

theorem total (j : J) :
    (∑ x ∈ B.block U j, ((S.graph B).deg x:ℝ)) =
      Grouping.weight (P := P) G (C.body j) := by
  rw [Packing.block,sum_map]
  change (∑ t : B.Keys j, ((S.graph B).deg (.inr ⟨j,t⟩):ℝ)) = _
  simp_rw [S.rep_degree B]
  rw [sum_fiberwise]
  rfl

theorem shore_load (j : J) (b : Bool) :
    (∑ x ∈ B.shore U j b, ((S.graph B).deg x:ℝ)) =
      Grouping.weight (P := P) G (if b then C.L j else C.R j) := by
  rw [Packing.shore,sum_map]
  change (∑ t ∈ univ.filter (fun t : B.Keys j => t.isLeft = b),
    ((S.graph B).deg (.inr ⟨j,t⟩):ℝ)) = _
  simp_rw [S.rep_degree B]
  rw [sum_fiberwise_eq_sum_filter]
  simp only [mem_filter,mem_univ,true_and,B.side_filter]
  rfl

theorem signed (reg : ∀ x, G.deg x = d) (j : J) (hr : (B.shore U j false).Nonempty) :
    (∑ x ∈ B.shore U j true, ((S.graph B).deg x:ℝ)) -
      (∑ x ∈ B.shore U j false, ((S.graph B).deg x:ℝ)) =
    (d:ℝ) * (((B.shore U j true).card:ℝ) - (B.shore U j false).card) := by
  rw [← card_pos,B.card_shore] at hr
  have nr : (B.label j).r ≠ 0 := Nat.ne_of_gt hr
  have non : (C.R j).Nonempty := nonempty_iff_ne_empty.mpr fun h =>
    nr ((B.label j).ordinary h)
  have size := congrArg (Nat.cast : ℕ → ℝ) ((B.label j).paired nr).2.2
  push_cast at size
  simp only [S.shore_load B,B.card_shore,↓reduceIte,Bool.false_eq_true]
  rw [C.signed G reg j non]
  congr 1
  linarith only [size]

end Support
end
end MultiTotal.Graph
