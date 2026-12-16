import MultiStep.Route
import TotalColoring.RestoreScalePowers

/-!
## A common threshold for the reserve estimates

For a fixed path length the numerator of the loss is bounded by a
constant times d to the power 4/5. This covers the logarithmic fees,
the bound on neighboring misses and the collision term at once.
-/

namespace MultiTotal.Walk

open Real
noncomputable section

private def lossConstant (γ t z : ℝ) : ℝ :=
  z * (2 * (6400 / (t * γ ^ 2) + 160 / γ) +
    2 * 10^8 * (100 / γ) + 4 * (100 / γ) * z)

private theorem loss_bound {d u γ t z l b P : ℝ}
    (dp : 0 < d) (gp : 0 < γ) (tp : 0 < t) (zn : 0 ≤ z)
    (low : γ * d / 5 ≤ u) (one : 1 ≤ P)
    (logs : l ≤ 16 * P) (miss : b ≤ P)
    (pay : 4 * lossConstant γ t z * P ≤ d) :
    z * (2 * (400 * l / (t * γ ^ 2 * d) + 2 * l / u) +
      (2 * 10^8 * b) * (100 / (γ * d)) +
      4 * (100 / (γ * d)) * z) ≤ 1 / 4 := by
  have pn := zero_le_one.trans one
  have up : 0 < u := lt_of_lt_of_le (by positivity) low
  have δ : 400 * l / (t * γ ^ 2 * d) ≤ 6400 * P / (t * γ ^ 2 * d) :=
    div_le_div_of_nonneg_right (by linarith only [logs]) (by positivity)
  have fee : 2 * l / u ≤ 160 * P / (γ * d) := by
    rw [div_le_div_iff₀ up (mul_pos gp dp)]
    linarith only [mul_le_mul_of_nonneg_right logs (mul_pos gp dp).le,
      mul_le_mul_of_nonneg_left low pn]
  have hits : (2 * 10^8 * b) * (100 / (γ * d)) ≤
      (2 * 10^8 * P) * (100 / (γ * d)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left miss (by norm_num)) (by positivity)
  have repeat_cost : 4 * (100 / (γ * d)) * z ≤ 4 * (100 / (γ * d)) * z * P :=
    le_mul_of_one_le_right (by positivity) one
  calc
    _ ≤ z * (2 * (6400 * P / (t * γ ^ 2 * d) + 160 * P / (γ * d)) +
        (2 * 10^8 * P) * (100 / (γ * d)) +
        4 * (100 / (γ * d)) * z * P) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add δ fee) (by norm_num)) hits) repeat_cost) zn
    _ = lossConstant γ t z * P / d := by
      unfold lossConstant
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ dp]
      linarith only [pay]

private theorem logs_le {d : ℝ} (one : 1 ≤ d) :
    (log d)^2 ≤ 16 * d^((4 : ℝ)/5) := by
  have dp := zero_lt_one.trans_le one
  have lg : log d ≤ 4 * d^((1 : ℝ)/4) := by
    rw [Real.rpow_def_of_pos dp]
    linarith only [Real.add_one_le_exp (Real.log d * (1/4))]
  calc
    _ ≤ (4 * d^((1 : ℝ)/4))^2 := pow_le_pow_left₀ (Real.log_nonneg one) lg 2
    _ = 16 * d^((1 : ℝ)/4 + 1/4) := by rw [Real.rpow_add dp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one
      (by norm_num)) (by norm_num)

theorem reserve_scale {γ η N t : ℝ} (gp : 0 < γ) (gl : γ ≤ 1)
    (nn : 0 ≤ N) (ep : 0 < η) (tiny : 13 * η ≤ 1) (tp : 0 < t) (L : ℝ) (h : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ u : ℝ, |u - γ / 4 * d| ≤ 3 →
      BoundaryScale d N γ η u ∧ 1 ≤ (log d)^2 ∧ (N + 2) * t * γ ≤ (log d)^2 ∧
      SmallLoss d h γ L t ((log d)^2) (2 * 10^8 * (d : ℝ)^((1 : ℝ)/3))
        (2 * (log d)^2) u := by
  let z := (flowLength γ L h : ℝ)
  let c := max 2 (4 * lossConstant γ t z)
  let w := max 1 (max ((N + 2) * t * γ) (max (500000 / γ) (40 * (N + 2) / (γ * η))))
  obtain ⟨D, big⟩ := TotalColoring.Restore.scale_powers c (le_max_left _ _)
  refine ⟨max D ⌈exp w⌉₊, ?_⟩
  intro d hd u close
  obtain ⟨high, lower⟩ := max_le_iff.mp hd
  obtain ⟨dp, _, _, _, budget, _⟩ := big d high
  have ed : exp w ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr lower)
  have wl : w ≤ log d := by
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log dp]
  obtain ⟨log1, rest⟩ := max_le_iff.mp wl
  obtain ⟨room, rest⟩ := max_le_iff.mp rest
  obtain ⟨large, many⟩ := max_le_iff.mp rest
  have ld : log d ≤ d := (Real.log_le_sub_one_of_pos dp).trans (sub_le_self _ zero_le_one)
  have one := log1.trans ld
  have sq : log d ≤ (log d)^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans log1) log1
  have sc : BoundaryScale d N γ η u :=
    ⟨dp, nn, gp, gl, ep.le, tiny, close,
      (div_le_iff₀' gp).mp (large.trans ld),
      (div_le_iff₀' (mul_pos gp ep)).mp (many.trans ld)⟩
  refine ⟨sc, log1.trans sq, room.trans sq, ?_⟩
  have power : 1 ≤ (d : ℝ)^((4 : ℝ)/5) := Real.one_le_rpow one (by norm_num)
  have miss : (d : ℝ)^((1 : ℝ)/3) ≤ (d : ℝ)^((4 : ℝ)/5) :=
    Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have pay : 4 * lossConstant γ t z * (d : ℝ)^((4 : ℝ)/5) ≤ d :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans power)).trans budget
  exact loss_bound dp gp tp (show 0 ≤ z from Nat.cast_nonneg _) sc.lower power (logs_le one) miss pay

end
end MultiTotal.Walk
