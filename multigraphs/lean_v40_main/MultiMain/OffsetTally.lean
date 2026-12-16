import MultiMain.ActualInput

/-! The two offsets have the same subtracted quotient. Their
difference is the signed difference of the original part sizes. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V) {d N : ℕ}

theorem offset_density (reg : ∀ x, G.deg x = d) (dp : 0 < d) (i : I) :
    density G P d i * d ≤ G.padOffset P d i ∧
    (G.padOffset P d i : ℝ) ≤ density G P d i * d + 2 := by
  refine ⟨?_,offset_bound reg dp i (density_eq G P dp i).le⟩
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr dp : (0 : ℝ) < d)
  rw [mul_assoc,← pow_two,← density_eq G P dp i]
  exact_mod_cast (G.padOffset_bounds P reg dp i).1

theorem offset_difference (reg : ∀ x, G.deg x = d) (dp : 0 < d) (i : I) :
    (G.padOffset P d i : ℝ) - G.padOffset P d (P.opposite i) =
      ((P.part i).card : ℝ) - (P.part (P.opposite i)).card := by
  have cap (j : I) : P.factor j * ((G.retainedPart P j).card / d) ≤ (P.part j).card := by
    apply Nat.le_of_mul_le_mul_right _ dp
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
      ((Nat.le_add_left _ _).trans_eq (G.load_balance P reg j))
  rw [padOffset,padOffset,Nat.cast_sub (cap i),Nat.cast_sub (cap (P.opposite i)),
    P.factor_opposite,G.retained_opposite]
  ring

theorem offset_sides (rdy : Ready N d) (bounds : G.PadBounds P N d) (i : I) :
    (padSide (G.padEmbed P N d) (i,true)).card =
      (padSide (G.padEmbed P N d) (i,false)).card + G.padOffset P d i := by
  obtain ⟨l,z⟩ := side_sizes (G.padEmbed P N d) i
  rw [l,z,G.padLong_size P rdy bounds,Fintype.card_fin]
  have np : 1 ≤ N := by exact_mod_cast rdy.scale
  exact (Nat.sub_add_cancel ((Nat.sub_le _ _).trans ((bounds.size i).trans
    (Nat.mul_le_mul_right d (show N + 2 ≤ 1000 * N by omega))))).symm

end
end MultiTotal.Stage
