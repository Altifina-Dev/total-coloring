import MultiMain.MainStages

/-! A reciprocal power of two in the interval in Section 5, followed
by the least power of two meeting the late-color requirement. -/

namespace MultiTotal.Stage

open TotalColoring.Reserve
open scoped Classical
noncomputable section

theorem dyadic_fraction (γ : ℝ) (gp : 0 < γ) (gl : γ ≤ 1) :
    ∃ j : ℕ, 2 ≤ j ∧ γ/32 < 4*share j ∧ 4*share j < γ/8 := by
  have room : 1 ≤ 96/γ := (one_le_div gp).mpr (by linarith)
  obtain ⟨j,fits,next⟩ := exists_nat_pow_near room (by norm_num : (1:ℝ) < 2)
  have f := (le_div_iff₀ gp).mp fits
  have n := (div_lt_iff₀ gp).mp next
  rw [pow_succ] at n
  have pos : 0 < (2:ℝ)^j := by positivity
  have large : 2 ≤ j := by
    by_contra! h
    have le := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show j ≤ 1 by omega)
    rw [pow_one] at le
    nlinarith
  refine ⟨j,large,?_⟩
  unfold share
  rw [← mul_div_assoc,mul_one]
  exact ⟨(lt_div_iff₀ pos).mpr (by linarith only [f]),
    (div_lt_iff₀ pos).mpr (by linarith only [n])⟩

theorem late_power {γ : ℝ} (gp : 0 < γ) (gl : γ ≤ 1/4) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ k r : ℕ,
      γ*d ≤ ((2^k:ℕ):ℝ) ∧ (∀ m : ℕ, γ*d ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
      ((2^k:ℕ):ℝ) < 2*γ*d ∧ r+2^k=d+2 ∧ r ≤ d ∧ d ≤ 2*r := by
  obtain ⟨D,upper⟩ := exists_nat_gt (2/γ)
  refine ⟨D,?_⟩
  intro d hd
  have lo : 2 < γ*d := by
    rw [mul_comm]
    exact (div_lt_iff₀ gp).mp (upper.trans_le (Nat.cast_le.mpr hd))
  obtain ⟨j,_,hj⟩ := exists_nat_pow_near (show 1 ≤ γ*d by linarith) (by norm_num : (1:ℝ) < 2)
  have ex : ∃ k : ℕ, γ*d ≤ (2:ℝ)^k := ⟨_,hj.le⟩
  let k := Nat.find ex
  have big : γ*d ≤ (2:ℝ)^k := Nat.find_spec ex
  have pos : k ≠ 0 := by
    intro eq
    rw [eq,pow_zero] at big
    linarith
  have small : (2:ℝ)^k < 2*γ*d := by
    have lt : (2:ℝ)^(k-1) < γ*d := lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
    have step : (2:ℝ)^k = 2 * 2^(k-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    rw [step]
    linarith
  have half : 2 * 2^k ≤ d := by
    have cmp := mul_le_mul_of_nonneg_right gl (Nat.cast_nonneg (α := ℝ) d)
    exact_mod_cast (show 2 * (2:ℝ)^k ≤ d by linarith)
  have two : 2 ≤ 2^k := by exact_mod_cast (show (2:ℝ) ≤ 2^k by linarith)
  refine ⟨k,d+2-2^k,by push_cast; exact big,?_,by push_cast; exact small,by omega,by omega,by omega⟩
  intro m hm
  push_cast at hm
  exact Nat.find_min' ex hm

end
end MultiTotal.Stage
