import TotalColoring.StagesSides

/-! The integer cutoff for the density tests is the floor of
the real cutoff on the host. The side orders are rounded upward. -/

namespace TotalColoring.Stages

open Host

noncomputable section

def window (L : ℝ) (d : ℕ) := ⌊L * d⌋₊

structure Window (L : ℝ) (d N : ℕ) : Prop where
  dn : d ≤ N
  lo : L*d/2 ≤ (N : ℝ)
  hi : (N : ℝ) ≤ L*d
  sides : sideOrder L d ≤ 1001 * N
  cap : 3003 * N ≤ d ^ 2

theorem window_ready {L : ℝ} {d : ℕ} (r : Host.Ready L d) (big : 3003 * L ≤ d) :
    Window L d (window L d) := by
  have large := mul_le_mul_of_nonneg_right r.scale (Nat.cast_nonneg (α := ℝ) d)
  rw [one_mul] at large
  have low : L * d < (window L d : ℝ) + 1 := Nat.lt_floor_add_one _
  have high : (window L d : ℝ) ≤ L * d := Nat.floor_le ((Nat.cast_nonneg _).trans large)
  refine ⟨Nat.le_floor large, by linarith only [low, r.degree, large], high, ?_, ?_⟩
  · have size : (sideOrder L d : ℝ) ≤ 1001 * (window L d : ℝ) := by
      linarith only [r.order_upper, low, large, r.degree]
    exact_mod_cast size
  · have bound : 3003 * (window L d : ℝ) ≤ (d : ℝ) ^ 2 := by
      linarith only [high, mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) d)]
    exact_mod_cast bound

end
end TotalColoring.Stages
