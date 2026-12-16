import MultiWalk.Actual

/-! The two completions have the same row formula. -/

namespace MultiTotal.Walk

theorem row_fraction {x y t δ : ℝ} (p : 0 < max x y)
    (gap : |x - y| ≤ δ * max x y) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    1 - δ ≤ (1 - t) + t * y / max x y ∧
    (1 - t) + t * y / max x y ≤ 1 := by
  have loss : 0 ≤ max x y - y := sub_nonneg.mpr (le_max_right _ _)
  have diff : max x y - y ≤ |x - y| := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, sub_self]
      exact abs_nonneg _
    · rw [max_eq_left h]
      exact le_abs_self _
  have small := (mul_le_of_le_one_left loss t1).trans (diff.trans gap)
  have pos := mul_nonneg t0 loss
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ p]
    nlinarith only [small]
  · rw [← le_sub_iff_add_le', div_le_iff₀ p]
    nlinarith only [pos]

theorem row_fraction_rev {x y t δ : ℝ} (p : 0 < max x y)
    (gap : |x - y| ≤ δ * max x y) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    1 - δ ≤ (1 - t) + t * x / max x y ∧
    (1 - t) + t * x / max x y ≤ 1 := by
  rw [max_comm, abs_sub_comm] at gap
  rw [max_comm] at p ⊢
  exact row_fraction p gap t0 t1

theorem cross_weight {x y m w : ℝ} (xl : 1 - 0.0002 ≤ x) (xu : x ≤ 1)
    (yl : 1 - 0.0002 ≤ y) (yu : y ≤ 1) (pos : 0 < m)
    (lo : m / 3 ≤ w) (hi : w ≤ m) :
    0.99 ≤ m * (x * y / w) ∧ x * y / w ≤ 3 / m := by
  have wp : 0 < w := lt_of_lt_of_le (by positivity) lo
  have ll : (1 - 0.0002 : ℝ) * (1 - 0.0002) ≤ x * y :=
    mul_le_mul xl yl (by norm_num) (by linarith)
  have hh : x * y ≤ 1 := (mul_le_of_le_one_left (by linarith : 0 ≤ y) xu).trans yu
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ wp]
    nlinarith only [hi, pos, mul_le_mul_of_nonneg_left ll pos.le]
  · rw [div_le_div_iff₀ wp pos]
    nlinarith only [lo, mul_le_mul_of_nonneg_right hh pos.le]

end MultiTotal.Walk
