import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
## From signed coverage to the two boundary estimates

For one block the offset and auxiliary count each cost at most twice
the degree. For a pair of blocks the common auxiliary count cancels
and the offset difference is exact, leaving only the two miss errors.
-/

namespace MultiTotal.Stage

theorem tally_bound {H A r k B β d N γ : ℝ} (identity : H + A = r * k - B)
    (auxlo : 0 ≤ A) (auxhi : A ≤ 2 * d) (low : β * d ≤ k) (high : k ≤ β * d + 2)
    (misses : |B| ≤ 2 * ((7 * N + 20000 / γ) * d))
    (gp : 0 < γ) (gu : γ ≤ 1) (rn : 0 ≤ r) (rd : r ≤ d) (dn : 0 ≤ d) :
    |H - r * β * d| ≤ (14 * N + 50000 / γ) * d := by
  have room : d ≤ d / γ := (le_div_iff₀ gp).mpr (mul_le_of_le_one_right dn gu)
  rw [abs_le] at misses ⊢
  simp only [div_eq_mul_inv] at room misses ⊢
  constructor
  · linarith only [identity, auxhi, mul_le_mul_of_nonneg_left low rn, misses.2, room, dn]
  · linarith only [identity, auxlo, mul_le_mul_of_nonneg_left high rn, misses.1, room, rd, dn]

theorem tally_pair {H₁ H₂ A₁ A₂ r k₁ k₂ B₁ B₂ s η d : ℝ}
    (left : H₁ + A₁ = r * k₁ - B₁) (right : H₂ + A₂ = r * k₂ - B₂)
    (aux : A₁ = A₂) (offset : k₁ - k₂ = s)
    (misses₁ : |B₁| ≤ 10 * η * d + d ^ (9 / 10 : ℝ))
    (misses₂ : |B₂| ≤ 10 * η * d + d ^ (9 / 10 : ℝ)) :
    |H₁ - H₂ - r * s| ≤ 20 * η * d + 2 * d ^ (9 / 10 : ℝ) := by
  have eq : H₁ - H₂ - r * s = B₂ - B₁ := by
    rw [← offset, mul_sub]
    linarith only [left, right, aux]
  rw [eq]
  exact (abs_sub _ _).trans (by linarith only [misses₁, misses₂])

end MultiTotal.Stage
