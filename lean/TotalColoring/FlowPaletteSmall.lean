import TotalColoring.FlowTailLog

/-! Fix the last splitting depth before choosing the contact scale.
Both contact bounds hold uniformly for all sufficiently small roots of
β, independently of the host and the degree. -/

namespace TotalColoring.Flow

noncomputable section

theorem palette_small {ν : ℝ} (np : 0 < ν) {k : ℕ} (kp : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℝ, 0 < w → w ≤ c →
      w^2 ≤ 1 ∧ tailTheta w ≤ (ν / (k:ℝ))^2 ∧
      w^2 ≤ (10:ℝ)^(-13:ℤ) * ν / (512 * 2^((k+1)^3)) := by
  let B := (10:ℝ)^(-13:ℤ) * ν / (512 * 2^((k+1)^3))
  have bp : 0 < B := by unfold B; positivity
  obtain ⟨c,cp,control⟩ := tail_log_small ((k:ℝ)/ν) 1 zero_lt_one
  refine ⟨min c (min 1 B),by positivity,?_⟩
  intro w wp small
  obtain ⟨wc,rest⟩ := le_min_iff.mp small
  obtain ⟨one,tiny⟩ := le_min_iff.mp rest
  have square : w^2 ≤ w := by
    rw [sq]
    exact mul_le_of_le_one_left wp.le one
  refine ⟨square.trans one,?_,square.trans tiny⟩
  obtain ⟨t1,high,_⟩ := control w wp wc
  have real : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  calc
    _ ≤ 1 / (((k:ℝ)/ν)^2) := one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_left₀ (by positivity) high 2).trans
        (pow_le_pow_right₀ t1 (by decide : (2:ℕ) ≤ 8)))
    _ = _ := by field_simp

end
end TotalColoring.Flow
