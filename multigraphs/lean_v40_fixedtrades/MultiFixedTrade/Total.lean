import MultiContacts.SignedGeometry
import MultiTrade.Result
import MultiSide.Layout

/-! Regularity fixes the sum of all the signed discrepancies,
irrespective of the choice of edge colors. -/

namespace MultiTotal.FixedTrade

open Finset Graph TotalColoring.Host Stage Trade
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] {G : Graph V E} {P : Parts I V} {d r p : ℕ}
    (reg : ∀ x, G.deg x = d) {i : I} (pair : P.opposite i ≠ i)

include reg pair

theorem difference_bound {η : ℝ} (hd : 0 < d)
    (den : ∀ a, P.opposite a ≠ a → density G P d a ≤ η) :
    |((P.part i).card:ℝ)-(P.part (P.opposite i)).card| ≤ 2*η*d := by
  have bound (j : I) (hj : P.opposite j ≠ j) : (G.partLoad P j:ℝ) ≤ η*d^2 := by
    rw [density_eq G P hd j]
    exact mul_le_mul_of_nonneg_right (den _ hj) (sq_nonneg _)
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  apply le_of_mul_le_mul_left _ pos
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos,← Stage.paired_diff G P reg pair]
  have la := bound i pair
  have lb := bound (P.opposite i) (by rw [P.inv]; exact Ne.symm pair)
  have a := Nat.cast_nonneg (α := ℝ) (G.partLoad P i)
  have b := Nat.cast_nonneg (α := ℝ) (G.partLoad P (P.opposite i))
  rw [abs_le]
  constructor <;> linarith only [a,b,la,lb]

theorem total (A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p))
    (pal : r+p = d+2) :
    let s := A.offset (P.part i) (P.part (P.opposite i)) (difference P i)
    ((∑ c, finalPart s c : ℤ):ℝ) =
      -2*((P.part i).card-(P.part (P.opposite i)).card:ℝ) - ∑ c, early s c := by
  intro s
  have load (a : I) : ∑ x ∈ P.part a, (G.spanning (G.keptEdges P)).deg x =
      G.partLoad P a := by
    unfold partLoad
    exact sum_congr rfl fun x _ => G.spanning_deg _ _
  have eq : (∑ c, s c) = Group.signedLate (d+2) (G.partLoad P i)
      (G.partLoad P (P.opposite i)) (difference P i) := by
    have card : Fintype.card (Fin r ⊕ Fin p) = d+2 := by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
    rw [← card]
    exact A.offset_total _ _ _ (load _) (load _)
  rw [Fintype.sum_sum_type] at eq
  have real := congrArg (Int.cast (R := ℝ)) eq
  simp only [Group.signedLate,difference,Int.cast_add,Int.cast_sub,Int.cast_natCast,
    Int.cast_mul,Int.cast_ofNat,Nat.cast_add,Nat.cast_ofNat] at real
  unfold early finalPart
  rw [← Int.cast_sum]
  linarith only [real,Stage.paired_diff G P reg pair]

end
end MultiTotal.FixedTrade
