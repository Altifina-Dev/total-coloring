import MultiSlot.PairedCounts

/-! On a tight or small bipartite core the ceiling in Theorem 5.6
is at most two. Section 5 sets the slot constant to 40(g₀ + 10). -/

namespace MultiTotal.Slots

theorem trade_numeric {C L : Type} [Fintype C] [Fintype L] {s : C ⊕ L → ℤ}
    {d : ℕ} {m : ℝ} (dp : 0 < d) (width : m ≤ 1.01*d)
    (h : Trade.bounds s d m (10^8)) :
    (∀ c, (s c).natAbs ≤ 2*(40*(10^8+10))) ∧ half s ≤ 0.5601*d := by
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have step : ⌈m/d⌉₊ ≤ 2 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ pos,Nat.cast_ofNat]
    linarith only [width,pos]
  constructor
  · intro c
    have point : |(s c:ℝ)| ≤ 40*((10:ℝ)^8+10)*⌈m/d⌉₊ := by
      rcases c with i | l
      · exact h.early i
      · exact h.late l
    have le : ((s c).natAbs:ℝ) ≤ 2*(40*((10:ℝ)^8+10)) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,mul_comm 2]
      exact point.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast step) (by positivity))
    exact_mod_cast le
  · rw [half_mass]
    have upper : Trade.mass s ≤ 0.55*d + 0.01*m := h.upper
    linarith only [upper,width]

end MultiTotal.Slots
