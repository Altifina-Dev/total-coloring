import MultiTrade.Result
import MultiContacts.SignedBasic
import MultiPlacement.OffsetsOrient

/-! The sum of the absolute late discrepancies on an unreplaced
pair is at most the size of the palette. -/

namespace MultiTotal.FixedTrade

open Finset Graph Bits Trade
open scoped Classical
noncomputable section

variable {p r d : ℕ} {m b κ δ γ : ℝ} {a : Bool} {s : Fin r ⊕ Fin p → ℤ}

structure LateCount (f : Fin p → ℤ) : Prop where
  point : ∀ i, |f i| ≤ 3
  sum : signedMass f ≤ p

theorem of_range {f : Fin p → ℤ} (range : ∀ i j, f i ≤ f j + 2)
    (bound : 100 * |∑ i, f i| ≤ (p:ℤ)) : LateCount f := by
  have sm : |∑ i, f i| ≤ (p:ℤ) := by omega
  constructor
  · intro i
    have pos : (0:ℝ) < p := Nat.cast_pos.mpr (Fin.pos i)
    have near := range_average (fun j => (f j:ℝ))
      (fun j k => by exact_mod_cast range j k) i
    rw [Fintype.card_fin,← Int.cast_sum] at near
    have one : |((∑ i, f i:ℤ):ℝ)/p| ≤ 1 := by
      rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul]
      exact_mod_cast sm
    have le : |(f i:ℝ)| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp near).1,(abs_le.mp near).2,
        (abs_le.mp one).1,(abs_le.mp one).2]
    exact_mod_cast le
  · have size := range_two f range
    rw [Fintype.card_fin,max_eq_left sm] at size
    unfold signedMass
    exact_mod_cast size

theorem low_bounds {θ η : ℝ} (sc : Attach.Scale p d θ γ η)
    (mp : 0 < m) (short : p ≤ d)
    (old : Placement.OffsetBounds (early s) a d m b (10^8) κ δ)
    (late : LateCount (finalPart s)) (low : mass s < θ*p) :
    bounds s d m (10^8) := by
  have dp : (0:ℝ) < d := by
    linarith only [sc.large,mul_le_mul_of_nonneg_right sc.gl (Nat.cast_nonneg (α := ℝ) d)]
  have one : (1:ℝ) ≤ ⌈m / d⌉₊ := by
    exact_mod_cast (show 1 ≤ ⌈m / d⌉₊ from Nat.ceil_pos.mpr (div_pos mp dp))
  have late' (i : Fin p) : |(finalPart s i:ℝ)| ≤ 3 := by exact_mod_cast late.point i
  refine ⟨le_of_lt (low.trans_le ?_),fun i => (late' i).trans
    (le_add_of_nonneg_right (by positivity)),?_,?_⟩
  · linarith only [mp,dp,Nat.cast_le (α := ℝ) |>.mpr short,
      mul_le_mul_of_nonneg_right sc.small (Nat.cast_nonneg (α := ℝ) p)]
  · intro c
    linarith only [one,old.individual c]
  · intro i
    linarith only [one,late' i]

end
end MultiTotal.FixedTrade
