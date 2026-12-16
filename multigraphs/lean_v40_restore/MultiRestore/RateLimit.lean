import MultiFactors.Power
import MultiRestore.Rates

/-! The stage width and the rounding error each fit in d divided
by the sixth power of the logarithm. One logarithmic factor then
covers the fixed coefficients in the candidate pool estimate. -/

namespace MultiTotal.Restore

open Real TotalColoring.Split

private theorem error_sixth {d : ℕ} (dp : 0 < (d:ℝ)) (high : 28^7 ≤ log d) :
    err d * (log d)^6 ≤ d := by
  have lp : 0 < log d := by linarith only [high]
  have sixth : (log d)^6 ≤ (d:ℝ)^((1:ℝ)/4) := by
    calc
      _ ≤ (log d / 28)^7 := by
        linarith only [mul_le_mul_of_nonneg_right high (pow_nonneg lp.le 6)]
      _ ≤ exp (log d / 28)^7 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith only [add_one_le_exp (log d / 28)]
      _ = _ := by
        rw [← exp_nat_mul,rpow_def_of_pos dp]
        congr 1
        push_cast
        ring
  refine (mul_le_mul_of_nonneg_left sixth (show 0 ≤ err d from rpow_nonneg dp.le _)).trans_eq ?_
  rw [err,← rpow_add dp]
  norm_num

private theorem pool_bound {d q : ℕ} {a b : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b)
    (dp : 0 < (d:ℝ)) (high : 28^7 ≤ log d) (cost : a+b ≤ log d)
    (width : q*Division.stageCount d ≤ d) :
    a*q + b*err d ≤ (d:ℝ)/(log d)^5 := by
  have lp : 0 < log d := by linarith only [high]
  have size : (q:ℝ)*(log d)^6 ≤ d := by
    have cap : (log d)^6 ≤ Division.stageCount d := Nat.le_ceil _
    exact (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)).trans (by exact_mod_cast width)
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ lp).mp
  linarith only [mul_le_mul_of_nonneg_left size an,
    mul_le_mul_of_nonneg_left (error_sixth dp high) bn,mul_le_mul_of_nonneg_right cost dp.le]

theorem rate_limit (N μ : ℕ) {γ : ℝ} (np : 0 < N) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ q : ℕ, q*Division.stageCount d ≤ d →
      rate d N q μ γ ≤ 1 ∧ rate d N q μ γ ≤ (log d)⁻¹ ^ 5 / (2002*(N:ℝ)) ∧
      2002*(N:ℝ)*d*rate d N q μ γ + err d ≤ (d:ℝ)/(log d)^5 := by
  let a := 6006/γ
  let b := 1 + 6006*N*((μ:ℝ)+1)*17/γ
  let cutoff := max (28^7) (a+b)
  refine ⟨⌈exp cutoff⌉₊,?_⟩
  intro d hd q width
  have ed : exp cutoff ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd)
  have dp := (exp_pos _).trans_le ed
  have large : cutoff ≤ log d := exp_le_exp.mp (by rwa [exp_log dp])
  obtain ⟨high,cost⟩ := max_le_iff.mp large
  have one : 1 ≤ log d := by linarith only [high]
  have total : 2002*(N:ℝ)*d*rate d N q μ γ + err d ≤ (d:ℝ)/(log d)^5 := by
    have an : 0 ≤ a := by unfold a; positivity
    have bn : 0 ≤ b := by unfold b; positivity
    refine le_trans (le_of_eq ?_) (pool_bound an bn dp high cost width)
    unfold a b rate
    field_simp
    ring
  have ratio : rate d N q μ γ ≤ (log d)⁻¹ ^ 5 / (2002*(N:ℝ)) := by
    rw [le_div_iff₀ (by positivity),inv_pow,← one_div]
    apply (mul_le_mul_iff_left₀ dp).mp
    rw [div_mul_eq_mul_div,one_mul,
      show rate d N q μ γ * (2002*(N:ℝ))*d = 2002*(N:ℝ)*d*rate d N q μ γ by ring]
    exact (le_add_of_nonneg_right (show 0 ≤ err d from rpow_nonneg dp.le _)).trans total
  refine ⟨ratio.trans ?_,ratio,total⟩
  have nn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from np)
  have fifth : 1 ≤ (log d)^5 := one_le_pow₀ one
  rw [div_le_iff₀ (by positivity),one_mul,inv_pow,← one_div]
  exact (div_le_one_of_le₀ fifth (zero_le_one.trans fifth)).trans (by linarith only [nn])

end MultiTotal.Restore
