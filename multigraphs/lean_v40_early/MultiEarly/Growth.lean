import MultiEarly.Estimates
import MultiMoving.Route

/-! Degree thresholds for the two switches and for the loss on
ordinary starts. All walk lengths and scalar parameters are fixed
before the degree grows. -/

namespace MultiTotal.Shortcut

open Filter

theorem changes_scale (m : ℕ) {γ : ℝ} (gp : 0 < γ) :
    ∀ᶠ d : ℕ in atTop, ChangesScale m d γ := by
  filter_upwards [boundary_scale gp,
    Transition.log_cost 2 (a := 0) (b := 7/8) (C := 2*(m:ℝ)+4) (ε := 1)
      (by norm_num) (by positivity) zero_lt_one] with d total cost
  rw [Real.rpow_zero,mul_one,one_mul] at cost
  refine ⟨?_,?_,total⟩
  · rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (sq_nonneg _)) (by positivity)).trans cost
  · exact (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Nat.cast_nonneg (α := ℝ) m])).trans cost

private theorem eighth_budget (C : ℝ) {a : ℝ} (ha : a < 1) :
    ∀ᶠ d : ℕ in atTop, C * (d:ℝ)^a ≤ 1/8*d := by
  filter_upwards [Transition.fixed_cost (C := |C|+1) (ε := 1/8) ha
    (by positivity) (by norm_num)] with d h
  rw [Real.rpow_one] at h
  exact (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans h

private theorem fixed_loss (n a p b : ℝ) :
    ∀ᶠ d : ℕ in atTop,
      n*(2*(a/d) + b*(d:ℝ)^((1:ℝ)/3)*(p/d) + 4*(p/d)*n) ≤ 1/4 := by
  filter_upwards [eventually_ge_atTop 1,
    eighth_budget (n*(2*a+4*p*n)) (a := 0) zero_lt_one,
    eighth_budget (n*b*p) (a := 1/3) (by norm_num)] with d one base visits
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  rw [Real.rpow_zero,mul_one] at base
  calc
    _ = (n*(2*a+4*p*n) + n*b*p*(d:ℝ)^((1:ℝ)/3))/d := by ring
    _ ≤ _ := (div_le_iff₀ dp).mpr (by linarith only [base,visits])

theorem small_loss_of_coefficient (h μ : ℕ) (γ L L₀ b : ℝ) :
    ∀ᶠ d : ℕ in atTop, SmallLoss d h γ L L₀ (b*(d:ℝ)^((1:ℝ)/3)) μ := by
  let n : ℝ := Walk.flowLength (γ/μ) L h
  let p := 100*(μ:ℝ)/γ
  let a := 5/γ
  let a' := L₀/(2*(1/(10*(μ:ℝ))))
  filter_upwards [fixed_loss n a p b,fixed_loss n a' p b] with d left right
  simp only [SmallLoss,error,← div_div _ _ (d:ℝ)]
  rcases le_total (a/d) (a'/d) with le | le
  · rw [max_eq_right le]
    exact right
  · rw [max_eq_left le]
    exact left

theorem small_loss_scale (h μ : ℕ) (γ L L₀ : ℝ) :
    ∀ᶠ d : ℕ in atTop, SmallLoss d h γ L L₀ (2*10^8*(d:ℝ)^((1:ℝ)/3)) μ :=
  small_loss_of_coefficient h μ γ L L₀ (2*10^8)

end MultiTotal.Shortcut
