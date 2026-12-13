import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Internal edge counts immediately after selecting the matchings,
before restoring regularity. Only the lower estimate on the number
of selected edges is needed. -/

namespace TotalColoring.Round

theorem density {k q t N : ℕ} (kp : 0 < k) (np : 0 < N) (qt : q * k ≤ t)
    {g x y z u E : ℝ} (gn : 0 ≤ g) (gl : g ≤ 1) (un : 0 ≤ u)
    (old : 2 * x ≤ (1 - g) * t * u) (trim : x - y ≤ q * u)
    (take : |z - ((1 - (1 : ℝ) / N) / k) * y| ≤ E * u) :
    2 * (x - z) ≤ ((1 - g) * ((t : ℝ) - q) + 2 * q / (k : ℝ) + q / (N : ℝ) + 2 * E) * u := by
  let ρ := (1 - (1 : ℝ) / N) / k
  have ko : (1 : ℝ) ≤ k := by exact_mod_cast kp
  have no : (1 : ℝ) ≤ N := by exact_mod_cast np
  have kp' := zero_lt_one.trans_le ko
  have np' := zero_lt_one.trans_le no
  have lo : 0 ≤ ρ :=
    div_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ no np'.le)) kp'.le
  have hi : ρ ≤ 1 / (k : ℝ) :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) kp'.le
  have unit : ρ ≤ 1 := hi.trans (div_le_one_of_le₀ ko kp'.le)
  have pay : (q : ℝ) - q / (N : ℝ) ≤ ρ * t := by
    calc
      _ = ρ * (q * (k : ℝ)) := by
        rw [mul_comm (q : ℝ), ← mul_assoc, show ρ * k = 1 - (1 : ℝ) / N from
          div_mul_cancel₀ _ kp'.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast qt) lo
  have parent : (1 - ρ) * ((1 - g) * t) ≤ (1 - g) * ((t : ℝ) - q) + q / (N : ℝ) := by
    have slack : 0 ≤ g * (q / (N : ℝ)) := mul_nonneg gn (by positivity)
    linarith only [mul_le_mul_of_nonneg_left pay (sub_nonneg.mpr gl), slack]
  have cost : 2 * ρ * q ≤ 2 * (q : ℝ) / k := by
    calc
      _ ≤ 2 * (1 / (k : ℝ)) * q := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num))
          (Nat.cast_nonneg _)
      _ = _ := by ring
  change |z - ρ * y| ≤ E * u at take
  linarith only [(abs_le.mp take).1, mul_le_mul_of_nonneg_left old (sub_nonneg.mpr unit),
    mul_le_mul_of_nonneg_left trim lo, mul_le_mul_of_nonneg_right parent un,
    mul_le_mul_of_nonneg_right cost un]

end TotalColoring.Round
