import MultiSplit.Plan

/-! All numerical bounds used for the reserve rows are fixed
before choosing k. The last two error budgets control the
total mass and the difference of the two deficits. -/

namespace MultiTotal.Rows

open Division
noncomputable section

structure Scale (μ N d p : ℕ) (θ z ξ η t b L : ℝ) : Prop where
  dp : 0 < (d:ℝ)
  mp : 0 < μ
  zp : 0 < z
  ztop : 20*z ≤ 1
  zd : 1 ≤ z*d
  large : 1 ≤ L
  small : η ≤ 0.8*(1/(10*(μ:ℝ)))
  en : 0 ≤ η
  eb : η ≤ b
  grouped : 2*θ ≤ 0.004*z
  paired : ξ ≤ 0.0005
  term : a₁ p z+5 ≤ 0.002*z*d
  log : d*(Real.log d)^3 ≤ t
  product : ((N:ℝ)+2)*d*(a₁ p z+5) ≤ t
  mass : t ≤ b*(4*z*d)*d
  signed : 2*t ≤ L*(4*z*d)

variable {μ N d p : ℕ} {θ z ξ η t b L k : ℝ} (s : Scale μ N d p θ z ξ η t b L)

include s in
theorem Scale.bounds (near : |k-5*z*d| ≤ 1) :
    0 < k ∧ 20*z*d/5 ≤ k ∧ 2*(θ*d) ≤ 0.001*k ∧
    k/d*(ξ*d)+(a₁ p z+5) ≤ 0.001*k ∧ t ≤ b*k*d ∧ 2*t ≤ L*k := by
  have lo : 4*z*d ≤ k := by linarith only [s.zd,(abs_le.mp near).1]
  have dp := s.dp
  have zp := s.zp
  have kp : 0 < k := lt_of_lt_of_le (by positivity) lo
  refine ⟨kp,by linarith only [lo],?_,?_,?_,?_⟩
  · linarith only [lo,mul_le_mul_of_nonneg_right s.grouped dp.le]
  · rw [mul_left_comm,div_mul_cancel₀ _ dp.ne']
    linarith only [lo,mul_le_mul_of_nonneg_right s.paired kp.le,s.term]
  · exact s.mass.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left lo (s.en.trans s.eb)) dp.le)
  · exact s.signed.trans (mul_le_mul_of_nonneg_left lo (by linarith only [s.large]))

end
end MultiTotal.Rows
