import MultiContacts.Costs
import MultiReplacement.Numeric
import MultiSide.Plain

/-! A common degree threshold for placement and the exchanges.
The estimates apply to every admissible palette split and reserve
degree, including those chosen after the threshold. -/

namespace MultiTotal.FixedTrade

open Filter Graph

structure Numeric (f μ N d r p k : ℕ) (z θ₁ θ₂ g b η κ δ : ℝ) : Prop where
  budget : Contacts.Costs f μ d z θ₁
  sc : FinalStep.Scale μ p d θ₂ θ₁ (20*z) k
  localScale : Attach.Scale p d θ₂ (20*z) η
  few : p ≤ N*d
  power : (μ:ℝ) ≤ g*k - 1 - 6*(d:ℝ)^((7:ℝ)/8)
  pal : r+p = d+2
  size : (p:ℝ) ≤ 2*(20*z)*d
  large : 50 ≤ d
  dp : 0 < d
  pp : 2 ≤ p
  pd : p ≤ d
  percent : (p:ℝ) ≤ d/100
  small : (p:ℝ) < fixedScale μ*d/4
  enough : d ≤ 2*r
  short : θ₁ < 1
  rate : 10^5*θ₂ ≤ θ₁
  bp : 0 ≤ b
  mass : 4*η ≤ b
  cost : κ+4*δ ≤ (20*z)/10000
  fee : κ+4*δ ≤ 1/20
  tiny : b ≤ (20*z)/10000
  trade : ((μ:ℝ)+1)*b ≤ θ₂*(20*z)
  limit : Side.limit d (20*z) η ≤ b*d
  early : 3*(d:ℝ)^((7:ℝ)/8) + 3 ≤ b*d
  tail : 2 + (d:ℝ)^((9:ℝ)/10)/(20*z) ≤ b*d

theorem numeric_errors {γ b η : ℝ} (gp : 0 < γ) (bp : 0 < b)
    (pay : η ≤ (b*γ/10000)^2) :
    ∀ᶠ d : ℕ in atTop, Side.limit d γ η ≤ b*d ∧
      3*(d:ℝ)^((7:ℝ)/8) + 3 ≤ b*d ∧ 2 + (d:ℝ)^((9:ℝ)/10)/γ ≤ b*d := by
  have root : Real.sqrt η ≤ b*γ/10000 := Real.sqrt_le_iff.mpr ⟨by positivity,pay⟩
  have hp : 0 < b/2 := by positivity
  filter_upwards [Residual.linear_budget 1002 hp,
    Transition.fixed_cost (a := 7/8) (b := 1) (C := 3) (by norm_num) (by norm_num) hp,
    Transition.fixed_cost (a := 9/10) (b := 1) (C := 1/γ) (by norm_num) (by positivity) hp]
    with d base early late
  rw [Real.rpow_one] at early late
  refine ⟨?_,by linarith only [early,base],?_⟩
  · have le : 5000*Real.sqrt η*d/γ ≤ b/2*d := by
      apply (div_le_iff₀ gp).mpr
      linarith only [mul_le_mul_of_nonneg_right root (Nat.cast_nonneg (α := ℝ) d)]
    unfold Side.limit
    linarith only [base,le]
  · rw [div_mul_eq_mul_div,one_mul] at late
    linarith only [base,late]

theorem numeric (f : ℕ) {μ N : ℕ} {θ₁ θ₂ z g b η κ δ : ℝ}
    (mp : 4 ≤ μ) (np : 1 ≤ N) (zp : 0 < z) (gl : 20*z ≤ 1/2)
    (small : 2*(20*z) < fixedScale μ/4) (tp : 0 < θ₁) (short : θ₁ < 1)
    (room : 2*θ₁ ≤ fixedScale μ*(20*z)/100) (eq : θ₂ = θ₁/(10^5*(μ:ℝ)))
    (gap : 0 < g) (ep : 0 < η) (tiny : η ≤ (20*z)^4/10^12)
    (mass : 4*η ≤ b) (pay : η ≤ (b*(20*z)/10000)^2)
    (trade : ((μ:ℝ)+1)*b ≤ θ₂*(20*z)) (fee : κ+4*δ ≤ (20*z)/10000) :
    ∀ᶠ d : ℕ in atTop, ∀ r p k : ℕ, r+p = d+2 → Even p → 20*z*d ≤ (p:ℝ) →
      (p:ℝ) ≤ 2*(20*z)*d → |(k:ℝ)-5*z*d| ≤ 1 →
      Numeric f μ N d r p k z θ₁ θ₂ g b η κ δ := by
  have gp : 0 < 20*z := by positivity
  have hp : 1 ≤ μ := by omega
  have hm : (1:ℝ) ≤ μ := by exact_mod_cast hp
  have pos : 0 < (μ:ℝ) := by linarith only [hm]
  have th : 0 < θ₂ := by rw [eq]; positivity
  have rate : 10^5*θ₂ ≤ θ₁ := by
    have mul := (eq_div_iff (by positivity : 10^5*(μ:ℝ) ≠ 0)).mp eq
    linarith only [mul,mul_le_mul_of_nonneg_left hm th.le]
  have bp : 0 < b := by linarith only [ep,mass]
  have narrow : b ≤ (20*z)/10000 := by
    have upper : θ₂ ≤ 1/10000 := by linarith only [rate,short]
    linarith only [trade,mul_nonneg pos.le bp.le,mul_le_mul_of_nonneg_right upper gp.le]
  obtain ⟨d₀,run⟩ := Replacement.numeric_near hp np gp gl tp short.le eq gap ep tiny
  filter_upwards [eventually_ge_atTop d₀,eventually_ge_atTop 50,
    Contacts.costs f mp zp gl tp short.le room,numeric_errors gp bp pay]
    with d hd large budget errors
  intro r p k pal even low high near
  obtain ⟨sc,final,few,power⟩ := run d hd p k even low high near
  have dp : 0 < d := by omega
  have dl : (0:ℝ) < d := Nat.cast_pos.mpr dp
  have bound : (p:ℝ) < fixedScale μ*d/4 := by
    linarith only [high,mul_lt_mul_of_pos_right small dl]
  have percent : (p:ℝ) ≤ d/100 := by
    linarith only [bound,mul_le_mul_of_nonneg_right (fixedScale_bounds mp).2.1 dl.le,dl]
  have pct : 100*p ≤ d := by
    exact_mod_cast (show 100*(p:ℝ) ≤ d by linarith only [percent])
  have pp : 2 ≤ p := by
    exact_mod_cast (show (2:ℝ) ≤ p by linarith only [sc.large,low])
  exact ⟨budget,final,sc,few,power,pal,high,large,dp,pp,by omega,percent,bound,by omega,
    short,rate,bp.le,mass,fee,by linarith only [fee,gl],narrow,trade,
    errors.1,errors.2.1,errors.2.2⟩

end MultiTotal.FixedTrade
