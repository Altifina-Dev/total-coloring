import TotalColoring.ReturnCores

/-! Numerical choices for the return estimate in Section 7. We use
the cut threshold b e d. This allows the stated walk length with
the one-sided variation estimate in the level argument. -/

namespace TotalColoring.Host.Parts

noncomputable section

def returnTime (m γ e b l : ℝ) : ℕ := 2 + ⌈160 * m / (γ * (1 / (3 * l) * b * e) ^ 2)⌉₊

theorem returnTime_two (m γ e b l : ℝ) : 2 ≤ returnTime m γ e b l :=
  Nat.le_add_right _ _

variable {m γ e b l D ε₀ : ℝ}

theorem return_loss_scale (mp : 0 < m) (gp : 0 < γ) (ep : 0 < e) (bp : 0 < b)
    (lp : 0 < l) (dp : 0 < D) :
    ∃ ℓ : ℝ, 5 / (γ * D) < ((returnTime m γ e b l : ℝ) - 1) * ℓ ∧
      m * D * (4 * ℓ) < (1 / (3 * l) / D / 2 * (b * e * D)) ^ 2 := by
  let a := 1 / (3 * l)
  let c := (a * b * e) ^ 2
  let ℓ := c / (32 * m * D)
  have ap : 0 < a := by unfold a; positivity
  have cp : 0 < c := by unfold c; positivity
  have pos : 0 < ℓ := by unfold ℓ; positivity
  refine ⟨ℓ, ?_, ?_⟩
  · have count : 160 * m / (γ * c) < (returnTime m γ e b l : ℝ) - 1 := by
      change 160 * m / (γ * c) < ((2 + ⌈160 * m / (γ * c)⌉₊ : ℕ) : ℝ) - 1
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith only [Nat.le_ceil (160 * m / (γ * c))]
    calc
      _ = 160 * m / (γ * c) * ℓ := by unfold ℓ; field_simp; norm_num
      _ < _ := mul_lt_mul_of_pos_right count pos
  · calc
      _ = c / 8 := by unfold ℓ; field_simp; norm_num
      _ < c / 4 := by linarith only [cp]
      _ = _ := by
        change (a * b * e) ^ 2 / 4 = (a / D / 2 * (b * e * D)) ^ 2
        field_simp
        norm_num

theorem return_bound_scale (mp : 0 < m) (gp : 0 < γ) (lp : 0 < l) (dp : 0 < D)
    (small : e ≤ γ ^ 2 / (150 * l)) (tiny : ε₀ ≤ γ / (45 * m * l)) :
    1 / (3 * l) / D + 5 / (γ * D) * (10 * e / γ + 3 * m * ε₀) ≤ 1 / (l * D) := by
  calc
    _ ≤ 1 / (3 * l) / D + 5 / (γ * D) *
        (10 * (γ ^ 2 / (150 * l)) / γ + 3 * m * (γ / (45 * m * l))) := by
      gcongr
    _ = _ := by field_simp; ring

end
end TotalColoring.Host.Parts
