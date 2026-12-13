import TotalColoring.EvenHostPowers
import Mathlib.Tactic.FieldSimp

/-! A common local lemma budget for matching and vertex sampling.
Write x for the fourth root of the degree. With exponential parameter
10 / x², the variance and dependency costs are bounded by 100 C and
4 C, while the error term contributes 10 x. -/

namespace TotalColoring.EvenHost

open Real

private theorem reserve {x : ℝ} (hx : 2 ≤ x) : 2 * x ^ 8 ≤ exp (9 * x) := by
  have pos : 0 ≤ x := by linarith
  calc
    _ ≤ x * x ^ 8 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = x ^ 9 := by ring
    _ ≤ exp x ^ 9 := pow_le_pow_left₀ pos (by linarith only [Real.add_one_le_exp x]) 9
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

private theorem risk {x C u : ℝ} (hC : 1 ≤ C) (large : 104 * C ≤ x) (size : u ≤ C * x ^ 4) :
    2 * exp (u * (10 / x ^ 2) ^ 2 - 10 / x ^ 2 * x ^ 3) ≤
      1 / x ^ 8 * exp (-(2 * (u * (2 / x ^ 4)))) := by
  have pos : 0 < x := by linarith
  have quad : u * (10 / x ^ 2) ^ 2 ≤ 100 * C := by
    refine (mul_le_mul_of_nonneg_right size (sq_nonneg _)).trans_eq ?_
    field_simp
    ring
  have dep : 2 * (u * (2 / x ^ 4)) ≤ 4 * C := by
    have le := mul_le_mul_of_nonneg_right size (show 0 ≤ 2 / x ^ 4 by positivity)
    refine (mul_le_mul_of_nonneg_left le (show (0 : ℝ) ≤ 2 by norm_num)).trans_eq ?_
    field_simp
    ring
  have gain : 10 / x ^ 2 * x ^ 3 = 10 * x := by field_simp
  let a := u * (10 / x ^ 2) ^ 2 - 10 / x ^ 2 * x ^ 3
  conv_rhs => rw [div_mul_eq_mul_div, one_mul]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = exp a * (2 * x ^ 8) := by unfold a; ring
    _ ≤ exp a * exp (9 * x) :=
      mul_le_mul_of_nonneg_left (reserve (by linarith only [large, hC])) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add]
      apply Real.exp_le_exp.mpr
      unfold a
      linarith only [large, quad, dep, gain]

theorem odd_budget (C : ℝ) (hC : 1 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ r w c : ℝ,
      0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ w ∧ w ≤ 1 / 2 ∧ 2 * d * w ≤ c ∧
      ∀ u : ℕ, (u : ℝ) ≤ C * d →
        2 * exp ((u : ℝ) * r ^ 2 - r * error d) ≤ w * exp (-(2 * (u * c))) := by
  obtain ⟨D, hD⟩ := exists_nat_gt ((104 * C) ^ 4)
  refine ⟨D, ?_⟩
  intro d hd
  let x := (d : ℝ) ^ ((1 : ℝ) / 4)
  have dn : (0 : ℝ) ≤ d := by positivity
  have large : 104 * C ≤ x := by
    have high : (104 * C) ^ 4 ≤ (d : ℝ) := hD.le.trans (Nat.cast_le.mpr hd)
    have root := Real.rpow_le_rpow (by positivity) high (show 0 ≤ (1 : ℝ) / 4 by norm_num)
    rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ 104 * C)] at root
    norm_num at root
    exact root
  have pos : 0 < x := by linarith
  have degree : (d : ℝ) = x ^ 4 := by
    unfold x
    rw [← Real.rpow_mul_natCast dn]
    norm_num
  have err : error d = x ^ 3 := by
    unfold error x
    rw [← Real.rpow_mul_natCast dn]
    norm_num
  refine ⟨10 / x ^ 2, 1 / x ^ 8, 2 / x ^ 4, by positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    exact le_trans (by norm_num : (10 : ℝ) ≤ 4 ^ 2)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [large, hC]) 2)
  · rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    exact le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 8)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [large, hC]) 8)
  · rw [degree]
    apply le_of_eq
    field_simp
  · intro u size
    rw [degree] at size
    rw [err]
    exact risk hC large size

end TotalColoring.EvenHost
