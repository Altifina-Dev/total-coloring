import MultiFactors.Schedule
import MultiSplit.Theorem

/-! Round the target reserve degree to an even integer. Both sides
of the division remain above the threshold in Lemma 14.2, including
when the initial degree has decreased by one. -/

namespace MultiTotal.Entry

theorem reserve_degree {z : ℝ} (p : ℕ) {d k : ℕ}
    (zp : 0 < z) (small : z ≤ 1 / 20) (large : 4 ≤ z*d)
    (room : (Division.b₀ p z : ℝ) ≤ 4*z*d) (kp : d-1 ≤ k) (even : Even k) :
    ∃ m : ℕ, |(m:ℝ)-5*z*d| ≤ 1 ∧ Even m ∧ Even (k-m) ∧ m ≤ k ∧
      4*z*d ≤ (m:ℝ) ∧ 10*z*d ≤ ((k-m:ℕ):ℝ) ∧ Division.Permitted p z k m := by
  obtain ⟨m,me,near⟩ := Division.reserve_degree d (γ := 20*z) (by positivity)
  rw [show 20*z*d/4 = 5*z*d by ring] at near
  obtain ⟨lo,hi⟩ := abs_le.mp near
  have start : (d:ℝ) ≤ k + 1 := by exact_mod_cast (show d ≤ k + 1 by omega)
  have limit := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) d)
  have low : 4*z*d ≤ (m:ℝ) := by linarith only [lo,large]
  have sub : m ≤ k := Nat.cast_le.mp
    (show (m:ℝ) ≤ k by linarith only [start,limit,large,hi])
  have high : 10*z*d ≤ ((k-m:ℕ):ℝ) := by
    rw [Nat.cast_sub sub]
    linarith only [start,limit,large,hi]
  have a : Division.b₀ p z ≤ m := Nat.cast_le.mp (room.trans low)
  have b : Division.b₀ p z ≤ k - m := Nat.cast_le.mp
    (show (Division.b₀ p z:ℝ) ≤ ((k-m:ℕ):ℝ) by linarith only [room,large,high])
  refine ⟨m,near,me,?_,sub,low,high,Or.inr (Or.inr ⟨me,a,by omega⟩)⟩
  rw [Nat.even_iff] at even me ⊢
  omega

end MultiTotal.Entry
