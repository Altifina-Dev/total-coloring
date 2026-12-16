import MultiBalance.PaperChoices

/-! A concrete nonempty range for the hypotheses used through
Theorem 5.3. This example does not choose the later parameters. -/

namespace MultiTotal.Graph

noncomputable section

theorem initial_constants :
    ∃ z a ρ : ℝ, 0 < z ∧ a ≤ 1/10000 ∧ 100*z ≤ ρ ∧ ρ ≤ a/400 ∧
      0 < weightThreshold z ∧ 100*z ≤ (weightThreshold z)^3/100 ∧
      z^2 ≤ weightThreshold z := by
  let z := Real.exp (-512)
  have zp : 0 < z := Real.exp_pos _
  have small : z ≤ 1/(2:ℝ)^255 := by
    have e : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) e 512
    rw [← Real.exp_nat_mul] at h
    norm_num only [Nat.cast_ofNat,mul_one] at h
    rw [show z = (Real.exp 512)⁻¹ from Real.exp_neg _,one_div]
    have bound : (2:ℝ)^255 ≤ Real.exp 512 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show (255:ℕ) ≤ 512 by decide)).trans h
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) bound
  have eq : weightThreshold z = 1/(1024:ℝ)^8 := by
    have id : 1/z^2 = Real.exp 1024 := by
      unfold z
      rw [← Real.exp_nat_mul,one_div,← Real.exp_neg]
      norm_num
    rw [weightThreshold,id,Real.log_exp]
  refine ⟨z,1/2^60,1/2^100,zp,by norm_num,?_,by norm_num,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 100)).trans (by norm_num)
  · rw [eq]
    positivity
  · rw [eq]
    exact (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 100)).trans (by norm_num)
  · rw [eq]
    exact (pow_le_pow_left₀ zp.le small 2).trans (by norm_num)

end
end MultiTotal.Graph
