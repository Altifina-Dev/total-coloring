import MultiTransition.CellPrice

/-! Combine the normalized charge from the signed discrepancy
with the changes in the copied cells. The linear part depends on
the ratio of the stage width to the initial degree. -/

namespace MultiTotal.Transition

open Filter TotalColoring.Split
noncomputable section

def drift (μ N : ℕ) (η δ : ℝ) := 256*(μ:ℝ)*η/(N*δ^2)

def localFee (d : ℕ) := (d:ℝ)^(-(1:ℝ)/9)

def signedFee (N d q : ℕ) (δ η : ℝ) := 6*η/((N:ℝ)*δ)*((q:ℝ)/d)

theorem charges (N μ : ℕ) {δ η : ℝ} (np : 0 < N) (mp : 0 < μ)
    (dp : 0 < δ) (ds : δ ≤ 1) (en : 0 ≤ η) :
    ∀ᶠ d : ℕ in atTop, ∀ q t : ℕ, δ*d/3 ≤ (t:ℝ) →
      signedFee N d q δ η + cellCost d N q μ δ η/t ≤
        drift μ N η δ*((q:ℝ)/d) + localFee d ∧ (22*err d+2)/t ≤ localFee d := by
  have coeff : 6*η/((N:ℝ)*δ) + 250*(μ:ℝ)*η/(N*δ^2) ≤ drift μ N η δ := by
    have eq : 6*η/((N:ℝ)*δ) = 6*δ*η/(N*δ^2) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [eq,← add_div,drift,div_le_div_iff_of_pos_right (by positivity)]
    have dm : δ ≤ (μ:ℝ) := ds.trans (Nat.one_le_cast.mpr mp)
    linarith only [mul_le_mul_of_nonneg_right dm en]
  filter_upwards [cell_price N μ np mp dp ds en] with d price
  intro q t room
  obtain ⟨cell,point⟩ := price q t room
  refine ⟨(add_le_add le_rfl cell).trans ?_,point⟩
  rw [signedFee,← add_assoc,← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right coeff (by positivity)) le_rfl

end
end MultiTotal.Transition
