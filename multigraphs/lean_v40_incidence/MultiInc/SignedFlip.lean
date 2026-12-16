import MultiSide.Layout
import MultiTrade.Result

/-! Reversing a paired core negates each signed discrepancy. Both
the sum of absolute values and the individual bounds are unchanged. -/

namespace MultiTotal.Stage

open TotalColoring.Host

variable {V E I C L : Type} {G : Graph V E} (P : Parts I V)
    (M : G.Painting (C ⊕ L)) (i : I)

theorem opposite_offset :
    M.offset (P.part (P.opposite i)) (P.part (P.opposite (P.opposite i)))
        (difference P (P.opposite i)) =
      fun c => -M.offset (P.part i) (P.part (P.opposite i)) (difference P i) c := by
  funext c
  unfold Graph.Painting.offset difference
  rw [P.inv]
  omega

variable [Fintype C] [Fintype L]

private theorem neg_mass (f : C ⊕ L → ℤ) :
    Trade.mass (fun c => -f c) = Trade.mass f := by
  simp only [Trade.mass,Bits.halfSum,Bits.signedMass,Trade.early,Trade.finalPart,
    Int.cast_neg,abs_neg]

private theorem neg_bounds {f : C ⊕ L → ℤ} {d : ℕ} {m g : ℝ} (h : Trade.bounds f d m g) :
    Trade.bounds (fun c => -f c) d m g := by
  refine ⟨(neg_mass f).trans_le h.upper,?_,?_,?_⟩
  · intro l
    simpa only [Trade.finalPart,Int.cast_neg,abs_neg] using h.point l
  · intro c
    simpa only [Trade.early,Int.cast_neg,abs_neg] using h.early c
  · intro l
    simpa only [Trade.finalPart,Int.cast_neg,abs_neg] using h.late l

theorem opposite_mass :
    Trade.mass (M.offset (P.part (P.opposite i)) (P.part (P.opposite (P.opposite i)))
        (difference P (P.opposite i))) =
      Trade.mass (M.offset (P.part i) (P.part (P.opposite i)) (difference P i)) := by
  rw [opposite_offset,neg_mass]

theorem opposite_bounds {d : ℕ} {g : ℝ} :
    Trade.bounds (M.offset (P.part (P.opposite i)) (P.part (P.opposite (P.opposite i)))
      (difference P (P.opposite i))) d
      (Walk.width (P.part (P.opposite i)) (P.part (P.opposite (P.opposite i)))) g ↔
    Trade.bounds (M.offset (P.part i) (P.part (P.opposite i)) (difference P i)) d
      (Walk.width (P.part i) (P.part (P.opposite i))) g := by
  rw [opposite_offset,P.inv]
  unfold Walk.width
  rw [max_comm]
  exact ⟨fun h => by simpa only [neg_neg] using neg_bounds h,neg_bounds⟩

end MultiTotal.Stage
