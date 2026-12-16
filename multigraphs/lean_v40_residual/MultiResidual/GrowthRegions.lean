import MultiResidual.Growth
import MultiRegions.Theorem
import MultiExpand.Initial
import MultiGroupBalance.Scale

/-! The cut and initial discrepancy estimates hold at one threshold
for all admissible numbers of early colors. -/

namespace MultiTotal.Residual

open Filter Division

theorem region_scale {μ N j : ℕ} (p : ℕ) {z γ n a β α b : ℝ}
    (mp : 0 < μ) (np : 1 ≤ N) (bp : 0 < β) (ap : 0 < α) (zp : 0 < z)
    (gp : 0 < γ) (pos : 0 < n) (bn : 0 ≤ b) (rep : 2*b ≤ 1/(10*(μ:ℝ)))
    (param : 1000*(μ:ℝ)*β = a*α) (tiny : 82*(μ:ℝ)*β ≤ a/4)
    (first : n+67*(μ:ℝ)*β ≤ N) (second : n+67*(μ:ℝ)*β ≤ 8*n)
    (fourth : 2*b*(n/(1/(10*(μ:ℝ)))) ≤ a/4) (few : n/(1/(10*(μ:ℝ))) ≤ j) :
    ∀ᶠ d : ℕ in atTop, Regions.Scale μ N d p j z γ n a β α b := by
  have nr : 0 < (N:ℝ) := Nat.cast_pos.mpr np
  have posA : 0 < a₁ p z + 5 := by unfold a₁ a₀; positivity
  filter_upwards [eventually_ge_atTop 10,
    Transition.fixed_cost (a := 7/4) (b := 2) (C := 45*N/γ) (ε := μ*β)
      (by norm_num) (by positivity) (by positivity),
    Transition.fixed_cost (a := 1) (b := 7/4) (C := N*(a₁ p z+5)) (ε := 1/3)
      (by norm_num) (by positivity) (by norm_num),
    Transition.log_cost 2 (a := 1) (b := 7/4) (C := N) (ε := 1/3)
      (by norm_num) nr (by norm_num),
    Transition.log_cost 3 (a := 1) (b := 7/4) (C := 2*(n/(1/(10*(μ:ℝ))))) (ε := 1/3)
      (by norm_num) (by positivity) (by norm_num)] with d big h c₀ c₂ c₃
  refine ⟨big,Nat.one_le_cast.mpr np,bp,ap,zp,bn,rep,param,tiny,?_,first,second,fourth,few,?_⟩
  · rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
    rw [mul_div_right_comm]
    exact h
  · rw [Real.rpow_one] at c₀ c₂ c₃
    linarith only [c₀,c₂,c₃]

theorem margins {γ η b : ℝ} (bp : 0 < b) (en : 0 ≤ η)
    (gain : 4*η/γ < 5*b) (cap : 2*η < b) :
    ∀ᶠ d : ℕ in atTop, ∀ r : ℕ, d ≤ 2*r → Expand.Margins d r γ η b := by
  filter_upwards [eventually_ge_atTop 1,
    Transition.fixed_cost (a := 4/5) (b := 1) (C := 4)
      (by norm_num) (by norm_num) (sub_pos.mpr gain),
    linear_budget 2 (sub_pos.mpr cap),
    Transition.fixed_cost (a := 1/3) (b := 7/8) (C := 3*10^8) (ε := 1)
      (by norm_num) (by norm_num) zero_lt_one] with d one h c small
  rw [Real.rpow_one] at h
  rw [one_mul] at small
  intro r half
  refine ⟨?_,?_,small,bp.le⟩
  · rw [mul_div_right_comm]
    linarith only [h]
  · have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
    have hl : (d:ℝ) ≤ 2*r := by exact_mod_cast half
    have le : η*(d:ℝ)^2/r ≤ 2*η*d :=
      (div_le_iff₀ rp).mpr (by
        linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ η*d by positivity)])
    linarith only [le,c]

theorem allowance {ε κ b μ : ℝ} (room : 4*(4*b/ε) < κ*(1/(10*μ))) :
    ∀ᶠ d : ℕ in atTop, 4*(4*b*d/ε)+Stage.allowance d ≤ κ*(1/(10*μ))*d := by
  filter_upwards [Transition.fixed_cost (a := 4/5) (b := 1) (C := 1)
    (by norm_num) zero_lt_one (sub_pos.mpr room)] with d h
  rw [one_mul,Real.rpow_one] at h
  unfold Stage.allowance
  rw [mul_div_right_comm]
  linarith only [h]

end MultiTotal.Residual
