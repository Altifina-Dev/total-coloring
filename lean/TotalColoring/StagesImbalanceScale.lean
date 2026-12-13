import TotalColoring.RestoreScalePowers
import TotalColoring.RestoreCrossLimit
import Mathlib.Tactic.FieldSimp

/-! Section 5. The size discrepancy of the sides and the number of
boundary incidences give the two leading terms. The stage errors are
bounded by a constant times the error of the initial sample. -/

namespace TotalColoring.Stages

open Finset Split Round Restore

theorem imbalance_main {L γ s d N r y z E : ℝ}
    (gp : 0 < γ) (gl : γ ≤ 1) (sp : 0 < s) (dp : 0 < d)
    (rn : 0 ≤ r) (rd : r ≤ d) (dn : d ≤ N) (lo : L * d / 2 ≤ N)
    (diff : |y - z| ≤ L / s * d + 2) (cap : E ≤ L / s * d ^ 2 + d) :
    2 * (r * |y / N - z / N|) + r * (2 * (E / N) / (γ * d / 3)) ≤
      16 * d / (γ * s) + (4 + 6 / γ) := by
  have np := dp.trans_le dn
  have ratio := div_le_one_of_le₀ (rd.trans dn) np.le
  have nn := div_nonneg rn np.le
  have scale : r / N * (L / s * d) ≤ 2 * d / s := by
    calc
      _ = (r * (L * d) / N) / s := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ sp.le
        rw [div_le_iff₀ np]
        linarith only [mul_le_mul_of_nonneg_left lo rn, mul_le_mul_of_nonneg_right rd np.le]
  have sides : r * |y / N - z / N| ≤ 2 * d / s + 2 := by
    rw [← sub_div, abs_div, abs_of_pos np, ← mul_div_assoc, mul_div_right_comm]
    linarith only [mul_le_mul_of_nonneg_left diff nn, scale, ratio]
  have count : r / N * E ≤ (2 * d / s + 1) * d := by
    have tmp : r / N * (L / s * d) + r / N ≤ 2 * d / s + 1 := add_le_add scale ratio
    linarith only [mul_le_mul_of_nonneg_left cap nn, mul_le_mul_of_nonneg_right tmp dp.le]
  have arcs : r * (2 * (E / N) / (γ * d / 3)) ≤ 12 * d / (γ * s) + 6 / γ := by
    calc
      _ = r / N * E * (6 / (γ * d)) := by
        field_simp
        ring
      _ ≤ (2 * d / s + 1) * d * (6 / (γ * d)) := mul_le_mul_of_nonneg_right count (by positivity)
      _ = _ := by
        field_simp
        ring
  have cmp : 2 * d / s ≤ 2 * d / (γ * s) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_of_le_one_left sp.le gl)
  simp only [div_eq_mul_inv] at sides arcs cmp ⊢
  linarith only [sides, arcs, cmp]

private theorem toll_estimate {L γ : ℝ} {d : ℕ} (dp : (0 : ℝ) < d)
    (gp : 0 < γ) {V : Type} (U : Finset V) (size : (U.card : ℝ) ≤ 1001 * (L * d)) :
    34 * err d + toll U d (γ*d/3) ≤ (70 + 51 * (1 + 1001 * L) / γ) * err d := by
  have en : 0 ≤ err d := Real.rpow_nonneg dp.le _
  have sub : ((d : ℝ) + U.card) * (17 * err d) / (γ * d / 3) ≤
      ((d : ℝ) + 1001 * (L * d)) * (17 * err d) / (γ * d / 3) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl size)
      (by positivity)) (by positivity)
  unfold toll
  refine (add_le_add le_rfl (add_le_add le_rfl sub)).trans_eq ?_
  field_simp
  ring

theorem imbalance_scale (L γ : ℝ) (lp : 1 ≤ L) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, (0 : ℝ) < d ∧
      ∀ n : ℕ, (n : ℝ) ≤ 3 * (Real.log d) ^ 6 →
      ∀ {V : Type} (U : Finset V), (U.card : ℝ) ≤ 1001 * (L * d) →
      4 + 6 / γ + n * (34 * err d + toll U d (γ*d/3)) + 2003 * L * eighth d ≤
        (d : ℝ) ^ ((9 : ℝ) / 10) := by
  let F := 70 + 51 * (1 + 1001 * L) / γ
  let C := 4 + 6 / γ + F + 2003 * L
  have lp' := zero_lt_one.trans_le lp
  have fp : 0 < F := by unfold F; positivity
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨B, ready⟩ := scale_powers 2 le_rfl
  refine ⟨max B ⌈C ^ 40⌉₊, ?_⟩
  intro d hd
  obtain ⟨base, big⟩ := max_le_iff.mp hd
  obtain ⟨dp, one, _, _, _, total⟩ := ready d base
  have unit : 1 ≤ (d : ℝ) := by
    exact_mod_cast (show 1 ≤ d from Nat.cast_pos.mp dp)
  have ep : 1 ≤ eighth d := Real.one_le_rpow unit (by norm_num)
  have power : C * eighth d ≤ (d : ℝ) ^ ((9 : ℝ) / 10) := by
    have large : C ^ 40 ≤ (d : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr big)
    have room : C ≤ (d : ℝ) ^ ((1 : ℝ) / 40) := by
      calc
        C = (C ^ 40) ^ ((1 : ℝ) / 40) := by
          rw [← Real.rpow_natCast_mul cp.le]
          norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) large (by norm_num)
    refine (mul_le_mul_of_nonneg_right room (zero_le_one.trans ep)).trans_eq ?_
    unfold eighth
    rw [← Real.rpow_add dp, show (1 : ℝ) / 40 + 7 / 8 = 9 / 10 by norm_num]
  refine ⟨dp, ?_⟩
  intro n steps V U size
  have stages : (n : ℝ) * err d ≤ eighth d := by
    have mono : (d : ℝ) ^ ((4 : ℝ) / 5) ≤ eighth d :=
      Real.rpow_le_rpow_of_exponent_le unit (by norm_num)
    have en := zero_le_one.trans one
    linarith only [total, mono, en, mul_le_mul_of_nonneg_right steps en,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) en]
  have cost : n * (34 * err d + toll U d (γ*d/3)) ≤ F * eighth d := by
    refine (mul_le_mul_of_nonneg_left (toll_estimate dp gp U size) (Nat.cast_nonneg n)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left stages fp.le
  have fixed := mul_le_mul_of_nonneg_left ep (by positivity : 0 ≤ 4 + 6 / γ)
  unfold C at power
  linarith only [fixed, cost, power]

end TotalColoring.Stages
