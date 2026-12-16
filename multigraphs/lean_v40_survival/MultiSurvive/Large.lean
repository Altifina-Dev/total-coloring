import MultiSurvive.Budget
import MultiLate.Powers

/-! A common asymptotic threshold, uniform in the size of the
graph and the choices of the two integer color counts. -/

namespace MultiTotal.Stage

open Filter TotalColoring.Reserve

structure Large (p d N m j : ℕ) (θ η t β : ℝ) : Prop where
  scale : LateScale d N m (4*share j) η t
  six : 6 ≤ (d:ℝ)^((7:ℝ)/8)
  tail : 2*(d:ℝ)^((9:ℝ)/10) ≤ η*d
  budget : ∀ k : ℕ, (4*share j)*d/5 ≤ k → (k:ℝ) ≤ share j*d →
    Budget p d N k θ (4*share j) η β

private theorem next_power {η : ℝ} (pos : 0 < η) :
    ∀ᶠ d : ℕ in atTop, 2*(d:ℝ)^((9:ℝ)/10) ≤ η*d := by
  obtain ⟨A,big⟩ := exists_nat_ge ((2/η)^10)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 1] with d hd one
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have step := Real.rpow_le_rpow (by positivity)
    (big.trans (Nat.cast_le.mpr hd)) (by norm_num : (0:ℝ) ≤ 1/10)
  rw [← Real.rpow_natCast_mul (by positivity)] at step
  norm_num at step
  have pay := mul_le_mul_of_nonneg_right step (show 0 ≤ (d:ℝ)^((9:ℝ)/10) by positivity)
  rw [← Real.rpow_add dp,show (1:ℝ)/10+9/10 = 1 by norm_num,Real.rpow_one,
    div_mul_eq_mul_div,div_le_iff₀' pos] at pay
  exact pay

theorem large_eventually (N m j : ℕ) (size : 2 ≤ N) {θ η t β : ℝ}
    (tp : 0 < θ) (ts : θ ≤ 1) (gl : 4*share j ≤ 1) (ep : 0 < η)
    (tiny : η ≤ (4*share j)^4/10^12) (protect : 0 < t) (bp : 0 < β) (bs : β ≤ 1/2) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ b : ℕ, (4*share j)*d ≤ ((2^b:ℕ):ℝ) →
      ((2^b:ℕ):ℝ) ≤ 2*(4*share j)*d → Large (2^b) d N m j θ η t β := by
  have gp : 0 < 4*share j := by unfold share; positivity
  obtain ⟨A,prep⟩ := late_scale N m gp ep protect
  obtain ⟨B,high⟩ := exists_nat_gt (1/(4*share j))
  apply eventually_atTop.mp
  filter_upwards [budget_eventually size tp ts gp gl ep.le tiny bp bs, survival_scale tp gp,
    next_power ep,eventually_ge_atTop A,eventually_ge_atTop B] with d ready s tail ha hb
  intro b low upper
  have two : 1 < (4*share j)*d := (div_lt_iff₀' gp).mp (high.trans_le (Nat.cast_le.mpr hb))
  have even : Even (2^b:ℕ) := by
    cases b with
    | zero => norm_num at low; exact False.elim (two.not_ge low)
    | succ b => rw [pow_succ,mul_comm]; exact even_two_mul _
  refine ⟨prep d ha,s.1,tail,fun k kl kh => ready _ k even low upper kl ?_⟩
  linarith only [kh]

end MultiTotal.Stage
