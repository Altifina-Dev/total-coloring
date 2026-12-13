import TotalColoring.SlotsTightPlacement

/-!
# Numerical bounds for simultaneous placement

Use the integer parts of u d / 32 and d / 5 for the two scales.
Here u is the exterior contact margin μ₁ and w is the square root
of β. The column bound leaves room for an error up to u d / 8 in
the count of incident edges of the specified color.
-/

namespace TotalColoring.Tight

structure PlacementScale (d m : ℕ) (μ u w : ℝ) : Prop where
  positive : 0 < m
  margin : 0 < u
  upper : u ≤ 1
  large : 64 ≤ u * d
  nonneg : 0 ≤ w
  tiny : 10^10 * (m : ℝ)^2 * w ≤ u^2
  sparse : 10^6 * μ * m ≤ 1

namespace PlacementScale

variable {d m : ℕ} {μ u w : ℝ} (h : PlacementScale d m μ u w)

include h

theorem bounds :
    ∃ c r : ℕ, 0 < c ∧ c ≤ r ∧ 2 ≤ r ∧
      (∀ n : ℕ, |(n : ℝ) - d| ≤ 100 * w * d → 4 * r ≤ n ∧ n ≤ 6 * r) ∧
      (∀ n a b : ℕ, |(n : ℝ) - d| ≤ 100 * w * d →
        (a : ℝ) ≤ 200 * w * d + u * d / 8 → (b : ℝ) ≤ (1 - u / 2) * d →
        a + b + 4 * c ≤ n) ∧
      (∀ t : ℕ, (t : ℝ) ≤ μ * d → 1600 * m * t ≤ r) ∧
      ∀ t : ℕ, (t : ℝ) ≤ 100 * w * (d : ℝ)^2 → 128 * m * t ≤ c^2 := by
  let c := ⌊u * d / 32⌋₊
  let r := d / 5
  have dn := Nat.cast_nonneg (α := ℝ) d
  have large := h.large
  have scale := mul_le_mul_of_nonneg_right h.upper dn
  have floor : (c : ℝ) ≤ u * d / 32 := Nat.floor_le (by linarith only [large])
  have close : u * d / 32 < (c : ℝ) + 1 := Nat.lt_floor_add_one _
  have low : u * d / 64 ≤ (c : ℝ) := by linarith only [close, large]
  have high : 5 * (r : ℝ) ≤ d := by exact_mod_cast (show 5 * r ≤ d by unfold r; omega)
  have rem : (d : ℝ) ≤ 5 * (r : ℝ) + 4 := by
    exact_mod_cast (show d ≤ 5 * r + 4 by unfold r; omega)
  have one : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from h.positive)
  have sq : (m : ℝ) ≤ (m : ℝ)^2 := by nlinarith only [one]
  have up : u^2 ≤ u := by nlinarith only [h.upper, h.margin]
  have tiny : 10^10 * w ≤ u := by
    linarith only [mul_le_mul_of_nonneg_right (one.trans sq) h.nonneg, h.tiny, up]
  have tinyD := mul_le_mul_of_nonneg_right tiny dn
  refine ⟨c, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < c by linarith only [low, large])
  · exact_mod_cast (show (c : ℝ) ≤ r by linarith only [floor, scale, large, rem])
  · exact_mod_cast (show (2 : ℝ) ≤ r by linarith only [large, scale, rem])
  · intro n hn
    obtain ⟨left, right⟩ := abs_le.mp hn
    constructor
    · exact_mod_cast (show 4 * (r : ℝ) ≤ n by linarith only [left, scale, tinyD, high, dn])
    · exact_mod_cast (show (n : ℝ) ≤ 6 * r by linarith only [right, scale, tinyD, large, rem])
  · intro n a b hn ha hb
    exact_mod_cast (show (a : ℝ) + b + 4 * c ≤ n by
      linarith only [(abs_le.mp hn).1, ha, hb, tinyD, floor, large])
  · intro t ht
    exact_mod_cast (show 1600 * (m : ℝ) * t ≤ r by
      linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) m),
        mul_le_mul_of_nonneg_right h.sparse dn, scale, large, rem])
  · intro t ht
    have budget : 10^10 * (m : ℝ) * w ≤ u^2 := by
      linarith only [h.tiny, mul_le_mul_of_nonneg_right sq h.nonneg]
    have square := pow_le_pow_left₀ (show 0 ≤ u * d / 64 by linarith only [large]) low 2
    exact_mod_cast (show 128 * (m : ℝ) * t ≤ (c : ℝ)^2 by
      linarith only [square, mul_le_mul_of_nonneg_right budget (sq_nonneg (d : ℝ)),
        mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) m), sq_nonneg (u * d)])

end PlacementScale
end TotalColoring.Tight
