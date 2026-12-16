import MultiWalk.CutNumbers
import Mathlib.Tactic.FieldSimp

/-! Choose the return scale and the stopped walk cutoff before the
density gap. The size of the test window also pays for the cutoff. -/

namespace MultiTotal.Walk

theorem stop_window (γ L H τ T : ℝ) (gp : 0 < γ) (gl : γ ≤ 1) (lp : 1 ≤ L)
    (hp : 0 < H) (tp : 0 < τ) (cp : 0 < T) :
    ∃ q n t₀ ε a : ℝ, 0 < q ∧ 0 < n ∧ 0 < t₀ ∧ 0 < ε ∧ 0 < a ∧ 4 / t₀ ≤ n ∧
      (∀ α : ℝ, 0 < α → α ≤ 1/2 → 2.5 * (q * α / 100) ≤ 0.9 * n) ∧
      t₀ + 2 * (100 / γ) ^ 2 * q + 600 * n * ε / γ ≤ 1 / L ∧ 2 ≤ a * n ∧
      10 * H * a ≤ T ∧ 10 * H * q * (100 / γ) ≤ τ := by
  let a := T / (10 * H)
  let n := max (2 / a) (16 * L)
  let t₀ := 1 / (4 * L)
  let q := min (τ / (10 * H * (100 / γ))) (1 / (8 * L * (100 / γ) ^ 2))
  let ε := γ / (2400 * n * L)
  have pos := zero_lt_one.trans_le lp
  have ap : 0 < a := by unfold a; positivity
  have np : 0 < n := by unfold n; positivity
  have qp : 0 < q := by unfold q; positivity
  have sp : 0 < t₀ := by unfold t₀; positivity
  have ep : 0 < ε := by unfold ε; positivity
  have low : 16 * L ≤ n := le_max_right _ _
  have bound : q ≤ 1 / (8 * L * (100 / γ) ^ 2) := min_le_right _ _
  refine ⟨q, n, t₀, ε, a, qp, np, sp, ep, ap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ low
    unfold t₀
    apply le_of_eq
    field_simp
    all_goals ring
  · intro α αp αl
    have cap : 1 ≤ 100 / γ := by
      rw [le_div_iff₀ gp]
      linarith only [gl]
    have small : q ≤ 1 := by
      refine bound.trans ?_
      rw [div_le_iff₀ (by positivity), one_mul]
      exact (show 1 ≤ 8 * L by linarith only [lp]).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ cap))
    linarith only [mul_le_of_le_one_left αp.le small, αl, low, lp]
  · have term₁ : 2 * (100 / γ) ^ 2 * q ≤ t₀ := by
      refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2 * (100 / γ) ^ 2)).trans_eq ?_
      unfold t₀
      field_simp
      all_goals ring
    have term₂ : 600 * n * ε / γ = t₀ := by
      unfold ε t₀
      field_simp
      all_goals ring
    have total : 4 * t₀ = 1 / L := by
      unfold t₀
      field_simp
    linarith only [term₁, term₂, total, sp]
  · exact (div_le_iff₀' ap).mp (show 2 / a ≤ n from le_max_left _ _)
  · exact (le_div_iff₀' (by positivity : 0 < 10 * H)).mp le_rfl
  · rw [mul_right_comm]
    exact (le_div_iff₀' (by positivity : 0 < 10 * H * (100 / γ))).mp (min_le_left _ _)

end MultiTotal.Walk
