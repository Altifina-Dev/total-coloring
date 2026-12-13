import TotalColoring.RestoreScalePowers
import Mathlib.Tactic.FieldSimp

/-! Section 7. The number of jump opportunities depends only on the
stopping parameters. Once it is fixed, the row deficits, missed steps
and repeated vertices together cost at most half the loss allowance. -/

namespace TotalColoring.Host

variable {L γ τ σ t C : ℝ}

theorem timing_horizon (tp : 0 < τ) (tl : τ ≤ 1) (sp : 0 < σ) (sl : σ ≤ 1)
    (fp : 0 < t) (fl : t ≤ 1) (cover : 1 + Real.log (100 / τ) / t ≤ C) :
    ∃ n : ℕ, σ * n ≤ C ∧ (1 - σ * t) ^ (n + 2) ≤ τ / 100 := by
  let k := Real.log (100 / τ)
  have kp : 0 ≤ k := Real.log_nonneg ((le_div_iff₀ tp).mpr (by linarith only [tl]))
  let n := ⌈k / (σ * t)⌉₊
  have lower : k ≤ (n : ℝ) * (σ * t) :=
    (div_le_iff₀ (mul_pos sp fp)).mp (Nat.le_ceil _)
  have upper : (n : ℝ) ≤ k / (σ * t) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨n, ?_, ?_⟩
  · calc
      _ ≤ σ * (k / (σ * t) + 1) := mul_le_mul_of_nonneg_left upper sp.le
      _ = σ + k / t := by field_simp; ring
      _ ≤ C := (add_le_add sl le_rfl).trans cover
  · have step : 0 ≤ 1 - σ * t := sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_right sl fp.le).trans ((one_mul t).trans_le fl))
    have growth : 1 - σ * t ≤ Real.exp (-(σ * t)) := by
      linarith only [Real.add_one_le_exp (-(σ * t))]
    calc
      _ ≤ Real.exp (-(σ * t)) ^ (n + 2) := pow_le_pow_left₀ step growth _
      _ ≤ Real.exp (-k) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        push_cast
        linarith only [lower, mul_pos sp fp]
      _ = τ / 100 := by
        rw [Real.exp_neg, show Real.exp k = 100 / τ from Real.exp_log (by positivity),
          inv_div]

private theorem timing_cost {A B : ℝ} (ap : 0 ≤ A) (bp : 0 ≤ B) (gp : 0 < γ) (tp : 0 < τ) :
    ∃ D : ℕ, ∀ d ≥ D, (0 : ℝ) < d ∧
      (A + B * (d : ℝ) ^ ((1 : ℝ) / 3)) / (γ * d) ≤ τ / 2 := by
  let c := 2 * (A + B) / (γ * τ)
  obtain ⟨D, large⟩ := Restore.scale_powers (max 2 c) (le_max_left _ _)
  refine ⟨D, ?_⟩
  intro d hd
  obtain ⟨dp, _, _, _, paid, _⟩ := large d hd
  have one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.cast_pos.mp dp)
  let u := (d : ℝ) ^ ((4 : ℝ) / 5)
  have major : 1 ≤ u := Real.one_le_rpow one (by norm_num)
  have minor : (d : ℝ) ^ ((1 : ℝ) / 3) ≤ u :=
    Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have room : c * u ≤ d :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans major)).trans paid
  unfold c at room
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos gp tp)] at room
  refine ⟨dp, (div_le_iff₀ (mul_pos gp dp)).mpr ?_⟩
  linarith only [room, mul_le_mul_of_nonneg_left major ap, mul_le_mul_of_nonneg_left minor bp]

theorem timing_errors (lp : 1 ≤ L) (gp : 0 < γ) (tp : 0 < τ) (n : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, (0 : ℝ) < d ∧ (n + 2 : ℝ) *
      (2 * (58 * (L + 2) / (γ * d)) +
        (2 * 85^4 * (d : ℝ) ^ ((1 : ℝ) / 3)) * (5 / (γ * d))) +
      4 * (5 / (γ * d)) * ((n : ℝ) + 2)^2 ≤ τ / 2 := by
  let A := (n + 2 : ℝ) * (116 * (L + 2)) + 20 * (n + 2 : ℝ)^2
  let B := (n + 2 : ℝ) * (10 * 85^4)
  have pos := zero_lt_one.trans_le lp
  have ap : 0 ≤ A := by unfold A; positivity
  have bp : 0 ≤ B := by unfold B; positivity
  obtain ⟨D, large⟩ := timing_cost ap bp gp tp
  refine ⟨D, ?_⟩
  intro d hd
  obtain ⟨dp, paid⟩ := large d hd
  refine ⟨dp, le_trans (le_of_eq ?_) paid⟩
  unfold A B
  ring

end TotalColoring.Host
