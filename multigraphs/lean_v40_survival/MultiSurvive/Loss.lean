import TotalColoring.ReserveDegrees

/-!
Absorb the two class errors and the reserve loss at a vertex. The
large-degree threshold depends on the small-core parameter and the
reserve fraction, before any choice of graph or of early colors.
-/

namespace MultiTotal.Stage

open Filter TotalColoring.Reserve

theorem survival_scale {θ₁ γ : ℝ} (tp : 0 < θ₁) (gp : 0 < γ) :
    ∀ᶠ d : ℕ in atTop, 6 ≤ (d:ℝ)^((7:ℝ)/8) ∧
      16 + 3*(d:ℝ)^((7:ℝ)/8) ≤ θ₁*γ*d/40 := by
  let c := max 6 (240 / (θ₁ * γ))
  obtain ⟨D,big⟩ := exists_nat_ge (c ^ 8)
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 1] with d hd one
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have low : c ≤ (d:ℝ)^((1:ℝ)/8) := by
    have cp : 0 ≤ c := le_trans (by norm_num) (le_max_left _ _)
    have h := Real.rpow_le_rpow (pow_nonneg cp 8)
      (big.trans (Nat.cast_le.mpr hd)) (by norm_num : (0:ℝ) ≤ 1/8)
    rw [← Real.rpow_natCast_mul cp] at h
    norm_num at h
    exact h
  have large : 6 ≤ (d:ℝ)^((7:ℝ)/8) :=
    ((le_max_left _ _).trans low).trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr one) (by norm_num))
  have paid : 240 / (θ₁ * γ) * (d:ℝ)^((7:ℝ)/8) ≤ d := by
    refine (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans low)
      (Real.rpow_nonneg pos.le _)).trans_eq ?_
    rw [← Real.rpow_add pos,show (1:ℝ)/8+7/8 = 1 by norm_num,Real.rpow_one]
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos tp gp)] at paid
  exact ⟨large,by linarith only [paid,large]⟩

theorem shore_survives {d j : ℕ} {b c a : ℝ}
    (scale : 6 ≤ (d:ℝ)^((7:ℝ)/8)) (initial : |c - share j * b| ≤ 6)
    (loss : c - 3*(d:ℝ)^((7:ℝ)/8) ≤ a) :
    share j * b - 4*(d:ℝ)^((7:ℝ)/8) ≤ a := by
  linarith only [(abs_le.mp initial).1,scale,loss]

theorem outside_survives {d p : ℕ} {θ₁ γ c a : ℝ} (tp : 0 ≤ θ₁)
    (size : (p:ℝ) ≤ 2*γ*d) (scale : 16 + 3*(d:ℝ)^((7:ℝ)/8) ≤ θ₁*γ*d/40)
    (initial : θ₁*γ*d/8 - 16 ≤ c) (loss : c - 3*(d:ℝ)^((7:ℝ)/8) ≤ a) :
    θ₁*p/20 ≤ a := by
  linarith only [mul_le_mul_of_nonneg_left size tp,scale,initial,loss]

end MultiTotal.Stage
