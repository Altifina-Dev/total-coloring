import MultiTransition.Cell
import MultiTransition.CellLimit

/-! Payment for the changes during degree restoration. Only the
part of the cell cost proportional to the stage width survives
at leading order. Both error terms have fixed coefficients once
the stage parameters have been chosen. -/

namespace MultiTotal.Transition

open Filter TotalColoring.Split

set_option maxHeartbeats 600000 in
private theorem cost_split {d N : ℕ} (q μ : ℕ) {δ : ℝ} (η : ℝ)
    (hd : 0 < d) (np : 0 < N) (pos : 0 < δ) :
    3*cellCost d N q μ δ η/δ =
      3*(6+66*(μ:ℝ)+11*(μ:ℝ)*δ)*η*q/(N*δ^2) +
      (3*(156+1122*(μ:ℝ)*η*((μ:ℝ)+1)+20*δ)/δ^2)*err d := by
  simp only [cellCost,Restore.groupRate,Restore.rate,Nat.cast_mul]
  field_simp
  ring

theorem cell_price (N μ : ℕ) {δ η : ℝ} (np : 0 < N) (mp : 0 < μ)
    (dp : 0 < δ) (ds : δ ≤ 1) (en : 0 ≤ η) :
    ∀ᶠ d : ℕ in atTop, ∀ q t : ℕ, δ*d/3 ≤ (t:ℝ) →
      cellCost d N q μ δ η/t ≤ 250*(μ:ℝ)*η/(N*δ^2)*((q:ℝ)/d) + (d:ℝ)^(-(1:ℝ)/9) ∧
      (22*err d+2)/t ≤ (d:ℝ)^(-(1:ℝ)/9) := by
  let c := 3*(156+1122*(μ:ℝ)*η*((μ:ℝ)+1)+20*δ)/δ^2
  have cn : 0 ≤ c := by unfold c; positivity
  filter_upwards [fixed_error c cn,point_price dp,
    eventually_ge_atTop 1] with d cell point one
  have hd : 0 < d := one
  have dr : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  intro q t room
  constructor
  · apply scale_cost hd dp room (by positivity)
    rw [cost_split q μ η hd np dp,add_mul]
    refine add_le_add ?_ cell
    have coeff : 3*(6+66*(μ:ℝ)+11*(μ:ℝ)*δ) ≤ 250*(μ:ℝ) := by
      linarith only [show (1:ℝ) ≤ μ from Nat.one_le_cast.mpr mp,
        mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) μ) ds]
    rw [mul_assoc _ ((q:ℝ)/d),div_mul_cancel₀ _ dr.ne',div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff en) (Nat.cast_nonneg _))
      (by positivity)
  · exact point t room

end MultiTotal.Transition
