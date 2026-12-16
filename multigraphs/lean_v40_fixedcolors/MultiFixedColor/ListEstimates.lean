import MultiFixedColor.ListTolerances

/-! The degree threshold absorbs the constant row losses and the
error at every type occurring in the chosen extraction. -/

namespace MultiTotal.FixedColor

open Typed
noncomputable section

variable {μ N J D m : ℕ} {t a w : ℝ} {q : ℕ → ℝ}
    (ch : Choices μ t a q) (large : Large μ N J D t a w q)

include ch large

theorem base_room (width : 100*w ≤ a/400) (low : 8*t*D ≤ (m:ℝ)) :
    Assemble.Room (listBase ch.mult ch.tp) m (a*D+2) (102*w*D) := by
  have cap := mul_le_mul_of_nonneg_right ch.first (Nat.cast_nonneg (α := ℝ) D)
  have pay := mul_le_mul_of_nonneg_left low
    ((listBase ch.mult ch.tp).tolerance_pos theorem_2_4).le
  have thin := mul_le_mul_of_nonneg_right width (Nat.cast_nonneg (α := ℝ) D)
  exact ⟨Nat.cast_le.mp (large.initial.trans low),by linarith only [cap,pay,large.room],
    by linarith only [cap,pay,thin,large.room]⟩

theorem type_room {j L : ℕ} {α ρ : ℝ}
    (sm : Small N α (q j) (w^2) ρ) (jl : 3 ≤ j) (jh : j ≤ J)
    (ll : 3 ≤ L) (lh : L ≤ j) (odd : Odd L) (low : 8*t*D ≤ (m:ℝ)) :
    Assemble.Room (listScale ch.mult j L jl odd ll) m (α*D+2) (q j*D + limit N (w^2)) := by
  have eq : lengthScale ch.mult ch.tp j L = listScale ch.mult j L jl odd ll := by
    simp [lengthScale,jl,odd,ll]
  rw [← eq]
  have pay := mul_le_mul_of_nonneg_left low
    ((lengthScale ch.mult ch.tp j L).tolerance_pos theorem_2_4).le
  have cap := mul_le_mul_of_nonneg_right (ch.later j L lh) (Nat.cast_nonneg (α := ℝ) D)
  have cost := large.cost j jh
  have small : α ≤ q j := by
    linarith only [sm.col,sm.positive,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) sm.positive.le]
  have lim : 0 ≤ limit N (w^2) := by unfold limit; positivity
  have term := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) D)
  exact ⟨Nat.cast_le.mp ((large.order j jh L lh).trans low),
    by linarith only [cap,pay,term,cost,lim],
    by linarith only [cap,pay,cost,lim]⟩

end
end MultiTotal.FixedColor
