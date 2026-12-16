import TotalColoring.RestoreTailBudget
import TotalColoring.RestoreLocal
import TotalColoring.SelectionLocalOpen
import TotalColoring.Resample

/-! A weighted upper-tail estimate for the independent protected-edge
choices in Section 7. We use both deviation scales with one local lemma. -/

namespace MultiTotal.Protect

open Finset Real TotalColoring TotalColoring.Selection
open scoped Classical
noncomputable section

private theorem exp_two {h z : ℝ} (hn : 0 ≤ h) (hl : h ≤ 1) (zn : 0 ≤ z) (zl : z ≤ 2) :
    exp (h*z) ≤ 1+(h+3*h^2)*z := by
  let x := h*z/2
  have xn : 0 ≤ x := by unfold x; positivity
  have xl : x ≤ 1 := by unfold x; nlinarith
  have small : |x| ≤ 1 := by rwa [abs_of_nonneg xn]
  have est := (abs_le.mp (Real.exp_bound small (by decide : 0 < 2))).2
  rw [sq_abs] at est
  norm_num [sum_range_succ, Nat.factorial] at est
  have one : exp x ≤ 1+x+x^2 := by linarith only [est,sq_nonneg x]
  calc
    _ = exp x ^ 2 := by rw [sq,← exp_add]; congr 1; unfold x; ring
    _ ≤ (1+x+x^2)^2 := pow_le_pow_left₀ (exp_pos _).le one 2
    _ ≤ 1+2*x+6*x^2 := by
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr xl))
        (show 0 ≤ 3+x by positivity)]
    _ ≤ _ := by
      dsimp [x]
      nlinarith only [mul_nonneg (sq_nonneg h) (mul_nonneg zn (sub_nonneg.mpr zl))]

variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A]
    (D : Source P A) (w : P → A → ℝ)

def mean (U : Finset P) := ∑ i ∈ U, ∑ a, D.atom i a * w i a

theorem upper (U : Finset P) {h m t : ℝ} (hn : 0 ≤ h) (hl : h ≤ 1)
    (bounds : ∀ i ∈ U, ∀ a, 0 ≤ w i a ∧ w i a ≤ 2) (cost : mean D w U ≤ m) :
    D.law.prob (fun f => m+t < ∑ i ∈ U, w i (f i)) ≤ exp (h^2*(3*m)-h*t) := by
  let F (i : P) (a : A) := exp (h*w i a)
  let M (i : P) := ∑ a, D.atom i a*w i a
  let k := h+3*h^2
  have term (i : P) (hi : i ∈ U) :
      (∑ a, D.atom i a*F i a) ≤ exp (k*M i) := by
    calc
      _ ≤ ∑ a, D.atom i a*(1+k*w i a) := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (exp_two hn hl (bounds i hi a).1 (bounds i hi a).2) (D.nonneg i a)
      _ = k*M i+1 := by
        simp only [M,mul_add,mul_one,sum_add_distrib,D.total,mul_sum]
        rw [add_comm]
        congr 1
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := Real.add_one_le_exp _
  have mgf : D.law.avg (fun f => exp (h * ∑ i ∈ U, w i (f i))) ≤ exp (k*m) := by
    calc
      _ = D.law.avg (fun f => ∏ i ∈ U, F i (f i)) := by simp only [mul_sum,Real.exp_sum,F]
      _ = ∏ i ∈ U, ∑ a, D.atom i a * F i a := D.product_avg U F
      _ ≤ ∏ i ∈ U, exp (k*M i) := Finset.prod_le_prod₀
        (fun i _ => sum_nonneg fun a _ => mul_nonneg (D.nonneg i a) (exp_pos _).le) term
      _ ≤ _ := by
        rw [← Real.exp_sum,← mul_sum]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left cost (by unfold k; positivity))
  have point (f : P → A) :
      (if m+t < ∑ i ∈ U, w i (f i) then exp (h*(m+t)) else 0) ≤
        exp (h * ∑ i ∈ U, w i (f i)) := by
    split
    · next e => exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left e.le hn)
    · exact (exp_pos _).le
  have total := (D.law.avg_le point).trans mgf
  rw [show h^2*(3*m)-h*t = k*m-h*(m+t) by unfold k; ring,exp_sub,le_div_iff₀ (exp_pos _)]
  refine le_trans (le_of_eq ?_) total
  simp only [Law.prob, Law.avg, sum_mul, ite_mul, mul_ite, mul_zero, zero_mul]

theorem singleton_budget (k : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, exp (18-(log d)^2) * (d:ℝ)^k ≤ 1 := by
  obtain ⟨D,large⟩ := exists_nat_gt (exp (20+k))
  refine ⟨D,?_⟩
  intro d hd
  have h := large.trans_le (Nat.cast_le.mpr hd)
  have dp := (exp_pos _).trans h
  have low := (Real.lt_log_iff_exp_lt dp).mpr h
  have e : 18-(log d)^2 + k*log d ≤ 0 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr low.le) (show 0 ≤ log d by linarith [Nat.cast_nonneg k (α := ℝ)]),
      low, Nat.cast_nonneg k (α := ℝ)]
  calc
    _ = exp (18-(log d)^2 + k*log d) := by rw [exp_add,exp_nat_mul,exp_log dp]
    _ ≤ 1 := Real.exp_le_one_iff.mpr e

end
end MultiTotal.Protect
