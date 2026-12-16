import Mathlib.Algebra.Order.Ring.Pow
import TotalColoring.RestoreScalePowers

/-!
## A stopping time uniform in the degree

The time horizon can grow when the stopping probability decreases.
Bernoulli's inequality controls the geometric tail with a fixed
upper bound on the product of the time and the stopping probability.
-/

namespace MultiTotal.Walk

private theorem geometric_product {x : ℝ} (xn : 0 ≤ x) (xl : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m * (m * x) ≤ 1 := by
  have lower : (m : ℝ) * x ≤ (1 + x) ^ m :=
    (le_add_of_nonneg_left zero_le_one).trans
      (one_add_mul_le_pow (by linarith only [xn]) m)
  refine (mul_le_mul_of_nonneg_left lower (pow_nonneg (sub_nonneg.mpr xl) m)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr xl) (by positivity))
    (by linarith only [sq_nonneg x])

theorem stop_tail {z τ : ℝ} (zp : 0 < z) (zl : z ≤ 1) (tp : 0 < τ) :
    ∃ H : ℝ, 0 < H ∧ ∀ s : ℝ, 0 < s → ∃ (σ : ℝ) (m : ℕ),
      0 < σ ∧ σ ≤ 1 ∧ σ ≤ s ∧ σ * m ≤ H ∧ 2 * σ + (1 - σ * z) ^ (m+2) ≤ τ / 2 := by
  let B := 4 / (τ * z)
  have bp : 0 < B := by unfold B; positivity
  refine ⟨B + 1, by positivity, ?_⟩
  intro s sp
  let σ := min 1 (min s (τ / 8))
  have pos : 0 < σ := by unfold σ; positivity
  have unit : σ ≤ 1 := min_le_left _ _
  obtain ⟨small, tiny⟩ : σ ≤ s ∧ σ ≤ τ / 8 := le_min_iff.mp (min_le_right _ _)
  let m := ⌈B / σ⌉₊
  refine ⟨σ, m, pos, unit, small, ?_, ?_⟩
  · have ceil : (m : ℝ) < B / σ + 1 := Nat.ceil_lt_add_one (by positivity)
    have upper := mul_lt_mul_of_pos_right ceil pos
    rw [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at upper
    linarith only [upper, unit]
  · have low : B ≤ m * σ := (div_le_iff₀ pos).mp (Nat.le_ceil _)
    have prod : 4 ≤ m * σ * (τ * z) := (div_le_iff₀ (mul_pos tp zp)).mp low
    have length : 4 ≤ ((↑(m+2 : ℕ) : ℝ) * (σ * z)) * τ := by
      push_cast
      linarith only [prod, mul_pos (mul_pos pos zp) tp]
    have cap : σ * z ≤ 1 := (mul_le_of_le_one_right pos.le zl).trans unit
    have tail := geometric_product (mul_pos pos zp).le cap (m+2)
    linarith only [tiny, mul_le_mul_of_nonneg_right tail tp.le,
      mul_le_mul_of_nonneg_left length (pow_nonneg (sub_nonneg.mpr cap) (m+2))]

end MultiTotal.Walk
