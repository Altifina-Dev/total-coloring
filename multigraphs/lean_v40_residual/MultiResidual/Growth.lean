import MultiEarly.Scale
import MultiRows.Limits
import MultiTransition.LogPowers

/-! A common choice for the unsigned and signed reserve errors.
The signed allowance grows with the degree, so the two walk losses
are estimated with this allowance inside the limit. -/

namespace MultiTotal.Residual

open Filter Division Shortcut

theorem linear_budget (C : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, C ≤ ε*d := by
  obtain ⟨A,hA⟩ := exists_nat_ge (C/ε)
  filter_upwards [eventually_ge_atTop A] with d hd
  exact (div_le_iff₀' ep).mp (hA.trans (Nat.cast_le.mpr hd))

private theorem log_lower (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C ≤ Real.log d := by
  obtain ⟨A,hA⟩ := exists_nat_ge (Real.exp C)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 1] with d hd one
  apply Real.exp_le_exp.mp
  rw [Real.exp_log (Nat.cast_pos.mpr one)]
  exact hA.trans (Nat.cast_le.mpr hd)

private theorem log_upper (k : ℕ) (C : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, C*(Real.log d)^k ≤ ε*d := by
  filter_upwards [log_lower 0,
    Transition.log_cost k (C := |C|+1) (a := 0) (b := 1) zero_lt_one
      (by positivity) ep] with d ld h
  rw [Real.rpow_zero,mul_one,Real.rpow_one] at h
  exact (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    (pow_nonneg ld k)).trans h

theorem rows_scale (N p : ℕ) {μ : ℕ} {θ z ξ η b : ℝ}
    (mp : 0 < μ) (zp : 0 < z) (ztop : 20*z ≤ 1) (bp : 0 < b)
    (small : η ≤ 0.8*(1/(10*(μ:ℝ)))) (en : 0 ≤ η) (eb : η ≤ b)
    (grouped : 2*θ ≤ 0.004*z) (paired : ξ ≤ 0.0005) :
    ∀ᶠ d : ℕ in atTop,
      Rows.Scale μ N d p θ z ξ η (d*(Real.log d)^3) b ((Real.log d)^4) := by
  filter_upwards [eventually_ge_atTop 1,linear_budget 1 zp,log_lower 1,
    linear_budget (a₁ p z+5) (ε := 0.002*z) (by positivity),
    log_lower (((N:ℝ)+2)*(a₁ p z+5)),log_lower (2/(4*z)),
    log_upper 3 1 (ε := b*(4*z)) (by positivity)] with d one zd ld term prod coeff budget
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have cube : 1 ≤ (Real.log d)^3 := one_le_pow₀ ld
  refine ⟨dp,mp,zp,ztop,zd,one_le_pow₀ ld,small,en,eb,grouped,paired,term,le_rfl,?_,?_,?_⟩
  · have hh := prod.trans (le_self_pow₀ ld (by decide : (3:ℕ) ≠ 0))
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hh dp.le).trans_eq (mul_comm _ _)
  · rw [one_mul,mul_assoc b] at budget
    rw [mul_comm (d:ℝ)]
    exact mul_le_mul_of_nonneg_right budget dp.le
  · have hh := (div_le_iff₀ (by positivity : 0 < 4*z)).mp coeff
    linarith only [mul_le_mul_of_nonneg_right hh
      (mul_nonneg dp.le (zero_le_one.trans cube))]

private theorem loss_term (k : ℕ) (n a p : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      n*(2*(a*(Real.log d)^k/d) + neighborsCost d*(p/d) + 4*(p/d)*n) ≤ ε := by
  let C := n*(2*10^8)*p
  have third : 0 < ε/3 := by positivity
  filter_upwards [eventually_ge_atTop 1,log_upper k (n*2*a) third,
    linear_budget (4*n*p*n) third,
    Transition.fixed_cost (a := 1/3) (b := 1) (C := |C|+1)
      (by norm_num) (by positivity) third] with d one coeff tail visits
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  rw [Real.rpow_one] at visits
  have mid : C*(d:ℝ)^((1:ℝ)/3) ≤ ε/3*d :=
    (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
      (Real.rpow_nonneg dp.le _)).trans visits
  calc
    _ = (n*2*a*(Real.log d)^k + C*(d:ℝ)^((1:ℝ)/3) + 4*n*p*n)/d := by
      unfold C neighborsCost
      ring
    _ ≤ ε := (div_le_iff₀ dp).mpr (by linarith only [coeff,mid,tail])

/-- Both choices of the maximum in the row error give a vanishing loss. -/
theorem walk_loss (μ : ℕ) (γ n : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, let p := 100*(μ:ℝ)/(γ*d)
      n*(2*Shortcut.error d γ ((Real.log d)^4) μ + neighborsCost d*p + 4*p*n) ≤ ε := by
  let p := 100*(μ:ℝ)/γ
  let a := 5/γ
  let b := 2*(1/(10*(μ:ℝ)))
  filter_upwards [loss_term 0 n a p ep,loss_term 4 n (1/b) p ep] with d left right
  rw [pow_zero,mul_one] at left
  rw [show 1/b*(Real.log d)^4 = (Real.log d)^4/b by ring] at right
  simp only [Shortcut.error,← div_div _ _ (d:ℝ)]
  rcases le_total (a/d) ((Real.log d)^4/b/d) with le | le
  · rw [max_eq_right le]
    exact right
  · rw [max_eq_left le]
    exact left

theorem small_loss (h μ : ℕ) (γ L : ℝ) :
    ∀ᶠ d : ℕ in atTop, SmallLoss d h γ L ((Real.log d)^4) (neighborsCost d) μ :=
  walk_loss μ γ (Walk.flowLength (γ/μ) L h) (by norm_num : (0:ℝ) < 1/4)

end MultiTotal.Residual
