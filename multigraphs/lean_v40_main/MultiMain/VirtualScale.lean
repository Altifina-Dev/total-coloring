import MultiStages.FeeScale

/-!
## A common threshold for the supply of virtual names

The strict inequality on the constants leaves room for the error in
the bound on receipts per padding graph. The threshold is chosen before
the graph and its parts.
-/

namespace MultiTotal.Protect

open TotalColoring.Split

theorem virtual_scale (j : ℕ) {η z : ℝ} (pos : 0 < z) (small : 48 * η < z) :
    ∃ D : ℕ, ∀ d ≥ D, 2 * ((2^j : ℕ) : ℝ) + 1 ≤ (d : ℝ) / 10 ∧
      (24 * η * d + 9 * err d) / z ≤ (d : ℝ) / 2 := by
  let δ := (z / 2 - 24 * η) / 9
  have dp : 0 < δ := by unfold δ; linarith only [small]
  obtain ⟨D, large⟩ := fee_scale 1 dp (by norm_num : (0 : ℝ) < 1) pos
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) 6 le_rfl
  refine ⟨max D ((2 * 2^j + 1) * 10), ?_⟩
  intro d hd
  obtain ⟨big, trim⟩ := max_le_iff.mp hd
  constructor
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
    exact_mod_cast trim
  · rw [div_le_iff₀ pos]
    have room := (large d big).low
    unfold δ at room
    linarith only [room]

end MultiTotal.Protect
