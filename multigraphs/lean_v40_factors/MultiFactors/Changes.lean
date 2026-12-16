import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Error accumulation in Proposition 14.3. The expected selection
removes the same proportion of the count as of the degree. Only
the discrepancy and the restoration cost enter the change in ratio. -/

namespace MultiTotal.Division

open Finset

variable {a a' s t q d ε c u D γ : ℝ}

theorem normalized_change (post : 0 < d-q) (dp : 0 < d)
    (sel : |s-q/d*a| ≤ ε) (restore : |a'-(a-s)| ≤ c) :
    |a'/(d-q)-a/d| ≤ (ε+c)/(d-q) := by
  have eq : a'/(d-q)-a/d = ((a'-(a-s))-(s-q/d*a))/(d-q) := by
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos post,add_comm ε c]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add restore sel)) post.le

theorem change_after (post : 0 < d-q) (dp : 0 < d)
    (mean : |t-q/d*a| ≤ u) (sel : |s-t| ≤ ε) (restore : |a'-(a-s)| ≤ c) :
    |a'/(d-q)-a/d| ≤ (ε+u+c)/(d-q) :=
  normalized_change post dp ((abs_sub_le _ t _).trans (add_le_add sel mean)) restore

theorem changes (a q : ℕ → ℝ) {m t : ℕ} {x : ℝ}
    (step : ∀ i < m, |a (i+1)-a i| ≤ c*q i + u)
    (total : ∑ i ∈ range m, q i ≤ D) (few : m ≤ 2*t+1)
    (cn : 0 ≤ c) (un : 0 ≤ u) :
    |a m - x| ≤ |a 0 - x| + c*D + ((2*t+1:ℕ):ℝ)*u := by
  have pay : |a m-a 0| ≤ c*D + ((2*t+1:ℕ):ℝ)*u := by
    rw [← sum_range_sub a m]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun i hi => step i (mem_range.mp hi))).trans ?_)
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range]
    exact add_le_add (mul_le_mul_of_nonneg_left total cn)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) un)
  linarith only [abs_sub_le (a m) (a 0) x,pay]

private theorem ratio_bound {b β : ℝ} (Dp : 0 < D) (gp : 0 < γ)
    (post : γ*D/3 ≤ d-q) (bn : 0 ≤ b) (small : 3*ε ≤ b*D^(β+1)) :
    ε/(d-q) ≤ b*D^β/γ := by
  have pos := (show 0 < γ*D/3 by positivity).trans_le post
  rw [div_le_div_iff₀ pos gp]
  rw [Real.rpow_add Dp,Real.rpow_one] at small
  have room := mul_le_mul_of_nonneg_left post (show 0 ≤ b*D^β by positivity)
  linarith only [room,mul_le_mul_of_nonneg_right small gp.le]

theorem change_count {A : ℝ} (Dp : 0 < D) (gp : 0 < γ) (dp : 0 < d)
    (post : γ*D/3 ≤ d-q) (scale : 3*(A+1) ≤ 10*D^((3:ℝ)/4))
    (mean : |t-q/d*a| ≤ A+1) (sel : |s-t| ≤ 17*D^((3:ℝ)/4))
    (restore : |a'-(a-s)| ≤ 23*D^((3:ℝ)/4)) :
    |a'/(d-q)-a/d| ≤ 130*D^(-(1:ℝ)/4)/γ := by
  have pos := (show 0 < γ*D/3 by positivity).trans_le post
  refine (change_after pos dp mean sel restore).trans
    (ratio_bound Dp gp post (by norm_num) ?_)
  rw [show -(1:ℝ)/4+1 = 3/4 by norm_num]
  linarith only [scale]

theorem change_induced {N y : ℝ} (Dp : 0 < D) (gp : 0 < γ) (dp : 0 < d)
    (post : γ*D/3 ≤ d-q) (yn : 0 ≤ y)
    (scale : 49*D^((3:ℝ)/4)+1 ≤ Real.sqrt N*D^((7:ℝ)/8))
    (mean : |t-q/d*a| ≤ (3*D^((3:ℝ)/4)+1)*y)
    (sel : |s-t| ≤ 7*Real.sqrt N*D^((7:ℝ)/8)*y)
    (restore : |a'-(a-s)| ≤ 46*D^((3:ℝ)/4)*y) :
    |a'/(d-q)-a/d| ≤ 24*Real.sqrt N*D^(-(1:ℝ)/8)*y/γ := by
  have pos := (show 0 < γ*D/3 by positivity).trans_le post
  rw [mul_right_comm (24*Real.sqrt N) _ y]
  refine (change_after pos dp mean sel restore).trans
    (ratio_bound Dp gp post (by positivity) ?_)
  rw [show -(1:ℝ)/8+1 = 7/8 by norm_num]
  linarith only [mul_le_mul_of_nonneg_right scale yn]

end MultiTotal.Division
