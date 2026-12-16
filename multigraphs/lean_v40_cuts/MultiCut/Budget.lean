import MultiWalk.CutNumbers
import Mathlib.Tactic.FieldSimp

/-!
## Choosing the parameters before the density gap

Allocate one quarter of 1 / L to each of the three contributions
to the return probability. The resulting choices work uniformly
for every density gap at most one half.
-/

namespace MultiTotal.Stage

theorem route_budget (γ L : ℝ) (gp : 0 < γ) (gl : γ ≤ 1) (lp : 1 ≤ L) :
    ∃ q n t₀ ε : ℝ, 0 < q ∧ 0 < n ∧ 0 < t₀ ∧ 0 < ε ∧ 4 / t₀ ≤ n ∧
      (∀ α : ℝ, 0 < α → α ≤ 1/2 → 2.5 * (q * α / 100) ≤ 0.9 * n) ∧
      t₀ + 2 * (100 / γ) ^ 2 * q + 600 * n * ε / γ ≤ 1 / L := by
  let t₀ := 1 / (4 * L)
  let n := 16 * L
  let q := 1 / (8 * L * (100 / γ) ^ 2)
  let ε := γ / (2400 * n * L)
  have pos := zero_lt_one.trans_le lp
  have np : 0 < n := by unfold n; positivity
  have qp : 0 < q := by unfold q; positivity
  have tp : 0 < t₀ := by unfold t₀; positivity
  have ep : 0 < ε := by unfold ε; positivity
  refine ⟨q, n, t₀, ε, qp, np, tp, ep, ?_, ?_, ?_⟩
  · unfold t₀ n
    apply le_of_eq
    field_simp
    all_goals ring
  · intro α ap al
    have cap : 1 ≤ 100 / γ := by
      rw [le_div_iff₀ gp]
      linarith only [gl]
    have small : q ≤ 1 := by
      unfold q
      rw [div_le_iff₀ (by positivity), one_mul]
      exact (show 1 ≤ 8 * L by linarith only [lp]).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ cap))
    have large : 1 ≤ n := by unfold n; linarith only [lp]
    linarith only [mul_le_of_le_one_left ap.le small, al, large]
  · have term₁ : 2 * (100 / γ) ^ 2 * q = t₀ := by
      unfold q t₀
      field_simp
      all_goals ring
    have term₂ : 600 * n * ε / γ = t₀ := by
      unfold ε t₀
      field_simp
      all_goals ring
    have total : 4 * t₀ = 1 / L := by
      unfold t₀
      field_simp
    linarith only [term₁, term₂, total, tp]

end MultiTotal.Stage
