import MultiTransition.Accumulate
import MultiEntry.Weaken

/-! The two errors after i stages. The contribution from copying is
the accumulated local error, so a quadratic allowance suffices. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

def pointFee (d i : ℕ) := (2*(i:ℝ)+1)*localFee d

def cellFee (d q i : ℕ) (b c : ℝ) :=
  2*b/3 + c*((q:ℝ)*i/d) + (2*(i:ℝ)+1)^2*localFee d

theorem point_nonneg (d i : ℕ) : 0 ≤ pointFee d i := by
  unfold pointFee localFee
  positivity

theorem cell_nonneg (d q i : ℕ) {b c : ℝ} (bn : 0 ≤ b) (cn : 0 ≤ c) :
    0 ≤ cellFee d q i b c := by
  unfold cellFee localFee
  positivity

theorem point_next (d i : ℕ) : pointFee d i + 2*localFee d = pointFee d (i+1) := by
  unfold pointFee
  push_cast
  ring

theorem cell_next (d q i : ℕ) (b c : ℝ) :
    cellFee d q i b c + c*((q:ℝ)/d) + pointFee d i + 2*localFee d ≤
      cellFee d q (i+1) b c := by
  have pn : 0 ≤ localFee d := by unfold localFee; positivity
  unfold cellFee pointFee
  push_cast
  simp only [div_eq_mul_inv]
  linarith only [pn,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) pn]

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] {T : Frame P C}
    {d q i j t : ℕ} {A : Finset E} {b c a w v e : ℝ}

theorem first_fees (h : T.Track A t j (2*b/3+e) e) (low : e ≤ localFee d) (q : ℕ) (c : ℝ) :
    T.Track A t j (cellFee d q 0 b c) (pointFee d 0) := by
  apply h.weaken
  · simpa only [cellFee,Nat.cast_zero,mul_zero,zero_div,zero_add,add_zero,one_pow,one_mul]
      using add_le_add_right low (2*b/3)
  · simpa only [pointFee,Nat.cast_zero,mul_zero,zero_add,one_mul] using low

theorem next_fees (h : T.Track A t j
    (cellFee d q i b c + v + (pointFee d i + localFee d) + a)
    (pointFee d i + localFee d + w))
    (cell : v+a ≤ c*((q:ℝ)/d) + localFee d) (point : w ≤ localFee d) :
    T.Track A t j (cellFee d q (i+1) b c) (pointFee d (i+1)) := by
  apply h.weaken
  · exact le_trans (by linarith only [cell]) (cell_next d q i b c)
  · linarith only [point,point_next d i]


end
end MultiTotal.Transition
