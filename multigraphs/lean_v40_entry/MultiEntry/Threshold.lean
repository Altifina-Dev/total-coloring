import MultiEntry.First

/-!
Choose the error of the first division independently of the size and
load parameters of the cores. For large degree the square of the
logarithm fits below the eighth root. This leaves half the tolerance
for the initial degree change and half for the division.
-/

namespace MultiTotal.Entry

open Division TotalColoring.Split Real

private theorem log_root {s : ℝ} (sp : 0 < s) (large : 24^3 ≤ log s) :
    (log s)^2 ≤ s^((1:ℝ)/8) := by
  have lp : 0 < log s := by linarith only [large]
  calc
    _ ≤ (log s / 24)^3 := by
      linarith only [mul_le_mul_of_nonneg_right large (sq_nonneg (log s))]
    _ ≤ exp (log s / 24)^3 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith only [add_one_le_exp (log s / 24)]
    _ = _ := by
      rw [← exp_nat_mul,rpow_def_of_pos sp]
      congr 1
      push_cast
      ring

private theorem first_total {s : ℕ} {z : ℝ} (zp : 0 < z) (big : 2 ≤ s)
    (lg : 24^3 ≤ log s) (inv : 4/z ≤ log s) (root : (log s)^2 ≤ (s:ℝ)^((1:ℝ)/8)) :
    5/((s-1:ℕ):ℝ) + (s:ℝ)^(-(1:ℝ)/8)/z ≤ tolerance s := by
  have base : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have sp := zero_lt_one.trans_le base
  have lp : 0 < log s := by linarith only [lg]
  have major : (log s)^2 ≤ s :=
    root.trans ((rpow_le_rpow_of_exponent_le base (show (1:ℝ)/8 ≤ 1 by norm_num)).trans_eq
      (rpow_one _))
  have one : 5/((s-1:ℕ):ℝ) ≤ 1/(4*log s) := by
    have pos : 0 < ((s-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ pos (by positivity),Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
    linarith only [major,lg,mul_le_mul_of_nonneg_right lg lp.le]
  have two : (s:ℝ)^(-(1:ℝ)/8)/z ≤ 1/(4*log s) := by
    have reciprocal : (s:ℝ)^(-(1:ℝ)/8) = 1/(s:ℝ)^((1:ℝ)/8) := by
      apply (eq_div_iff (by positivity)).mpr
      rw [← rpow_add sp]
      norm_num
    have paid : 4*log s ≤ (s:ℝ)^((1:ℝ)/8)*z := by
      have aux := mul_le_mul_of_nonneg_right ((div_le_iff₀ zp).mp inv) lp.le
      linarith only [aux,mul_le_mul_of_nonneg_right root zp.le]
    rw [reciprocal,div_div]
    exact one_div_le_one_div_of_le (by positivity) paid
  apply (add_le_add one two).trans_eq
  unfold tolerance
  rw [← add_div,div_eq_div_iff (by positivity) (by positivity)]
  ring

private theorem first_error {s : ℕ} {z : ℝ} (zp : 0 < z) (base : (1:ℝ) ≤ s) :
    3*err s ≤ (s:ℝ)^(-(1:ℝ)/8)/z * (4*z*s) := by
  have sp := zero_lt_one.trans_le base
  have high : err s ≤ (s:ℝ)^((7:ℝ)/8) :=
    rpow_le_rpow_of_exponent_le base (by norm_num)
  calc
    _ ≤ 4*(s:ℝ)^((7:ℝ)/8) :=
      mul_le_mul (by norm_num) high (rpow_nonneg sp.le _) (by norm_num)
    _ = _ := by
      rw [show (7:ℝ)/8 = -1/8 + 1 by norm_num,rpow_add sp,rpow_one,
        show 4*z*(s:ℝ) = z*(4*s) by ring,← mul_assoc _ z (4*(s:ℝ)),div_mul_cancel₀ _ zp.ne']
      ring

set_option maxHeartbeats 600000 in
theorem first_threshold (p μ j : ℕ) {z : ℝ} (zp : 0 < z) (small : z ≤ 1/20) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∃ t : ℝ, t = (s:ℝ)^(-(1:ℝ)/8)/z ∧
      ∀ b η θ : ℝ, 0 < θ →
        allowance μ s η (numberBound μ s (2*η*s^2) θ) ≤ 2*b/3 →
        numberBound μ s (2*η*s^2) θ * (a₁ p z + 5) ≤ s*(log s)^3 →
        FirstScale p μ j s b η θ z t := by
  let cost := max (b₀ p z:ℝ) (80*μ*(a₁ p z+5))
  let reserve := 15+2*j*(a₁ p z+5)+(a₁ p z+5)
  let cutoff := max (24^3) (max (4/z) (max (cost/(4*z)) (reserve+2*Plan.price p j z)))
  obtain ⟨s₀,large⟩ := exists_nat_ge (exp cutoff)
  refine ⟨s₀,fun s hs => ?_⟩
  have ed : exp cutoff ≤ s := large.trans (Nat.cast_le.mpr hs)
  have sp := (exp_pos _).trans_le ed
  have enough : cutoff ≤ log s := exp_le_exp.mp (by rwa [exp_log sp])
  obtain ⟨lg,rest⟩ := max_le_iff.mp enough
  obtain ⟨inv,more⟩ := max_le_iff.mp rest
  obtain ⟨pay,charge⟩ := max_le_iff.mp more
  have logs : log s ≤ (s:ℝ)-1 := log_le_sub_one_of_pos sp
  have big : 2 ≤ s := by exact_mod_cast (show (2:ℝ) ≤ s by linarith only [lg,logs])
  have base : (1:ℝ) ≤ s := by linarith only [lg,logs]
  have one : 1 ≤ log s := by linarith only [lg]
  have sq : log s ≤ (log s)^2 := le_self_pow₀ one (by decide)
  have root := log_root sp lg
  have r := sq.trans root
  have lr : log s ≤ (s:ℝ) := logs.trans (sub_le_self _ zero_le_one)
  have largeZ : 4 ≤ z*s := by
    rw [mul_comm,← div_le_iff₀ zp]
    exact inv.trans lr
  have budgetZ : cost ≤ 4*z*s := by
    rw [mul_comm (4*z),← div_le_iff₀ (by positivity)]
    exact pay.trans lr
  obtain ⟨cap,localCost⟩ := max_le_iff.mp budgetZ
  have low : z*(log s)^6 ≤ ((s-1:ℕ):ℝ) := by
    have power : (log s)^6 ≤ (s:ℝ) := by
      refine (pow_le_pow_left₀ (zero_le_one.trans one) r 6).trans ?_
      rw [← rpow_mul_natCast sp.le]
      exact (rpow_le_rpow_of_exponent_le base (by norm_num : (1:ℝ)/8*((6:ℕ):ℝ) ≤ 1)).trans_eq
        (rpow_one _)
    rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
    linarith only [lg,logs,mul_le_mul_of_nonneg_left power zp.le,
      mul_le_mul_of_nonneg_right small sp.le]
  have paid : reserve+2*Plan.price p j z ≤ err s :=
    charge.trans (r.trans (rpow_le_rpow_of_exponent_le base (by norm_num)))
  have chargeN : 0 ≤ reserve := by
    have pos := Plan.cost_pos p zp
    unfold reserve
    positivity
  have en : 0 ≤ err s := rpow_nonneg sp.le _
  have split := first_error zp base
  refine ⟨(s:ℝ)^(-(1:ℝ)/8)/z,rfl,fun b η θ tp budget core => ?_⟩
  exact ⟨tp,big,small,largeZ,cap,low,budget,by positivity,
    (show 2*Plan.price p j z ≤ 3*err s by linarith only [chargeN,paid,en]).trans split,
    split,first_total zp big lg inv root,localCost,core,
    by linarith only [lg,sq],paid.trans (by linarith only [en])⟩

end MultiTotal.Entry
