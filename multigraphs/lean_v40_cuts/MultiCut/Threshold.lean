import MultiTotalNext.SelectedBounds

namespace MultiTotal.Graph

open Selection

theorem route_threshold (N : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 72 * (3 * rate N n) ≤ ε ∧ 1000 * (3 * rate N n) ≤ 1 := by
  obtain ⟨n₀,h⟩ := exists_nat_gt (max (216 * (N:ℝ) / ε) (3000 * (N:ℝ)))
  refine ⟨n₀, ?_⟩
  intro n hn
  have big := h.trans_le (Nat.cast_le.mpr hn)
  have a := (div_lt_iff₀ ep).mp ((le_max_left _ _).trans_lt big)
  have b := (le_max_right _ _).trans_lt big
  have np : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) b
  simp only [rate, ← mul_div_assoc, mul_one]
  constructor <;> rw [div_le_iff₀ np] <;> linarith only [a,b]

end MultiTotal.Graph
