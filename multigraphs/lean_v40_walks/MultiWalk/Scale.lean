import TotalColoring.ReturnDiagonalScale

/-! The exact time and threshold of Lemma 9.3. We can take a
slightly smaller loss threshold in the strict coarea inequality
because the ceiling leaves a full step in the time budget. -/

namespace MultiTotal.Walk

noncomputable section

def duration (γ c : ℝ) : ℕ := 2 + ⌈100 / (γ * c)⌉₊

theorem return_scale {N D t β γ : ℝ}
    (np : 0 < N) (dp : 0 < D) (tp : 0 < t) (bp : 0 < β) (gp : 0 < γ) :
    let c := (t * β)^2 / (16 * N)
    let h := duration γ c
    2 ≤ h ∧ ∃ e : ℝ, 100 / (γ * D) < ((h : ℝ) - 1) * e ∧
      N * D * (4 * e) < (t / D / 2 * (β * D)) ^ 2 := by
  intro c h
  have cp : 0 < c := by unfold c; positivity
  have h2 : 2 ≤ h := Nat.le_add_right _ _
  have lt : 100 / (γ * c) < (h : ℝ) - 1 := by
    unfold h duration
    push_cast
    linarith only [Nat.le_ceil (100 / (γ * c))]
  have pos : 0 < (h : ℝ) - 1 := lt_trans (by positivity) lt
  have m : 100 / (γ * D) / ((h : ℝ) - 1) < c / D := by
    apply (div_lt_iff₀ pos).mpr
    have e := (div_lt_iff₀ (by positivity : 0 < γ * c)).mp lt
    field_simp
    linarith only [e]
  obtain ⟨e, small, high⟩ := exists_between m
  refine ⟨h2, e, (div_lt_iff₀' pos).mp small, ?_⟩
  have le := mul_lt_mul_of_pos_left high (show 0 < N * D * 4 by positivity)
  have eq : N * D * 4 * (c / D) = (t / D / 2 * (β * D))^2 := by
    unfold c
    field_simp
    all_goals ring
  rw [← eq, ← mul_assoc]
  exact le

theorem return_value {N D t k γ ε l : ℝ} (dp : 0 < D) (gp : 0 < γ) (lp : 0 < l)
    (budget : t + 2 * (100 / γ) ^ 2 * k + 600 * N * ε / γ ≤ 1 / l) :
    t / D + 100 / (γ * D) * (2 * (100 / (γ * D)) * (k * D) + 6 * N * ε) ≤ 1 / (l * D) := by
  refine le_trans (b := (t + 2 * (100 / γ) ^ 2 * k + 600 * N * ε / γ) / D) ?_ ?_
  · apply le_of_eq
    field_simp
    all_goals ring
  exact (div_le_div_of_nonneg_right budget dp.le).trans_eq (by field_simp)

end
end MultiTotal.Walk
