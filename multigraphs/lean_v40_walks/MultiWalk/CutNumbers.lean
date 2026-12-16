import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! The numerical comparisons in the proof of Lemma 9.1. The share
is a fraction w of the original degree, and u is its normalization.
The bound e accounts for both counting errors. -/

namespace MultiTotal.Walk

variable {N D u w a b t q z β k α : ℝ}

theorem actual_small (dp : 0 < D) (wp : 0 < w) (up : 0 < u) (bp : 0 < β)
    (en : 0 ≤ a) (normal : u ≤ w * D) (size : t ≤ 1.9 * N * D)
    (scale : a * (1.9 * N * D) ≤ w * β * D^2)
    (low : q / u < 3.5 * β * D) (pay : w * b ≤ q + a * t) :
    b < 5 * β * D ^ 2 := by
  have one := (div_lt_iff₀ up).mp low
  have two := mul_le_mul_of_nonneg_left normal (by positivity : 0 ≤ 3.5 * β * D)
  have three := (mul_le_mul_of_nonneg_left size en).trans scale
  apply lt_of_mul_lt_mul_left _ wp.le
  linarith only [one,two,three,pay,show 0 < w * β * D^2 by positivity]

theorem virtual_few (dp : 0 < D) (bp : 0 < β)
    (low : b < 5 * β * D^2) (pay : 0.85 * D * t ≤ b) : t < 6 * β * D := by
  apply lt_of_mul_lt_mul_left _ dp.le
  linarith only [pay,low,show 0 < β * D^2 by positivity]

theorem final_contradiction (dp : 0 < D) (bp : 0 < β) (ap : 0 < α)
    (param : 100 * β = k * α) (size : k / 4 * D ≤ z)
    (bound : α * D * z ≤ b + D * t)
    (low : b < 5 * β * D^2) (few : t < 6 * β * D) : False := by
  have a := mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ α * D)
  have c := mul_lt_mul_of_pos_left few dp
  have eq := congrArg (· * D^2) param
  linarith only [a,bound,low,c,eq,show 0 < β * D^2 by positivity]

end MultiTotal.Walk
