import MultiAssemble.Tolerances

/-! Numerical conditions of the prescribed palette theorem.
The same estimates apply to the larger shore and to a single part. -/

namespace MultiTotal.Assemble

open Typed
noncomputable section

variable {N J D m : ℕ} {a z : ℝ} {q : ℕ → ℝ}
    (ch : Choices a q) (large : Large N J D a z q)

structure Room (r : CoreScale) (m : ℕ) (rows cols : ℝ) : Prop where
  order : r.minOrder theorem_2_4 ≤ m
  row : rows ≤ r.tolerance theorem_2_4*m
  col : cols ≤ r.tolerance theorem_2_4*m

include ch large

theorem base_room (width : 100*z ≤ a/400) (low : 0.49*D ≤ (m:ℝ)) :
    Room base m (a*D+2) (102*z*D) := by
  have cap := mul_le_mul_of_nonneg_right ch.first (Nat.cast_nonneg (α := ℝ) m)
  have pay := mul_le_mul_of_nonneg_left low ch.positive.le
  have thin := mul_le_mul_of_nonneg_right width (Nat.cast_nonneg (α := ℝ) D)
  exact ⟨Nat.cast_le.mp (large.initial.trans low),by linarith only [cap,pay,large.room],
    by linarith only [cap,pay,thin,large.room]⟩

theorem type_room {j L : ℕ} {α ρ : ℝ}
    (sm : Small N α (q j) (z^2) ρ) (jl : 3 ≤ j) (jh : j ≤ J)
    (ll : 3 ≤ L) (lh : L ≤ j) (odd : Odd L) (low : 0.49*D ≤ (m:ℝ)) :
    Room (scale j L jl odd ll) m (α*D+2) (q j*D + limit N (z^2)) := by
  have eq : lengthScale j L = scale j L jl odd ll := by
    simp [lengthScale,jl,odd,ll]
  rw [← eq]
  have pay := mul_le_mul_of_nonneg_left low (ch.pos j).le
  have cap := mul_le_mul_of_nonneg_right (ch.later j L lh) (Nat.cast_nonneg (α := ℝ) m)
  have cost := large.cost j jh
  have small : α ≤ q j := by
    linarith only [sm.col,sm.positive,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) sm.positive.le]
  have lim : 0 ≤ limit N (z^2) := by unfold limit; positivity
  have term := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) D)
  exact ⟨Nat.cast_le.mp ((large.order j jh L lh).trans low),
    by linarith only [cap,pay,term,cost,lim],
    by linarith only [cap,pay,cost,lim]⟩

end
end MultiTotal.Assemble
