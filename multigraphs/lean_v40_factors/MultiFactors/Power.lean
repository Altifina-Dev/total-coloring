import MultiTotalNext.RoundWidth

/-!
For Proposition 14.3 the dyadic width must also exceed a fixed
threshold for the divisions. The sixth power of the logarithm,
even after rounding up, fits into the degree with any fixed
multiplicative margin.
-/

namespace MultiTotal.Division

open Real
noncomputable section

def stageCount (D : ℕ) := ⌈(Real.log D)^6⌉₊

theorem stage_power (b : ℕ) {z : ℝ} (zp : 0 < z) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ n : ℕ, 1 ≤ n ∧ b ≤ 2^n ∧ 1 ≤ z*(stageCount D:ℝ) ∧
      D < 2*(2^n)*stageCount D ∧ 2^n*stageCount D ≤ D := by
  obtain ⟨m,width⟩ := Stage.width
  let L : ℝ := max (max 1 (1/z)) (4*((b:ℝ)+1)*7^7)
  obtain ⟨k,large⟩ := exists_nat_ge (exp L)
  refine ⟨max m k,fun D hD => ?_⟩
  obtain ⟨hm,hk⟩ := max_le_iff.mp hD
  obtain ⟨n,w⟩ := width D hm
  have ed : exp L ≤ D := large.trans (Nat.cast_le.mpr hk)
  have dp := (exp_pos _).trans_le ed
  have lg : L ≤ log D := exp_le_exp.mp (by rwa [exp_log dp])
  obtain ⟨first,big⟩ := max_le_iff.mp lg
  obtain ⟨one,inv⟩ := max_le_iff.mp first
  have nn := zero_le_one.trans one
  have sixth : log D ≤ log D ^ 6 := by
    simpa using pow_le_pow_right₀ one (show 1 ≤ (6:ℕ) by decide)
  have enough : 1 ≤ z * (stageCount D:ℝ) := by
    rw [mul_comm,← div_le_iff₀ zp]
    exact (inv.trans sixth).trans (Nat.le_ceil _)
  have compare : 4*((b:ℝ)+1)*log D^6 ≤ D := by
    calc
      _ ≤ (log D / 7)^7 := by
        linarith only [mul_le_mul_of_nonneg_right big (pow_nonneg nn 6)]
      _ ≤ exp (log D / 7)^7 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith only [Real.add_one_le_exp (log D / 7)]
      _ = D := by
        rw [← exp_nat_mul,show ((7:ℕ):ℝ)*(log D/7) = log D by push_cast; ring,exp_log dp]
  have ceil : (stageCount D:ℝ) < log D^6 + 1 := Nat.ceil_lt_add_one (by positivity)
  have small : (stageCount D:ℝ) ≤ 2*log D^6 := by linarith only [one,sixth,ceil]
  have room : 2*((b:ℝ)+1)*(stageCount D:ℝ) ≤ D := by
    linarith only [compare,mul_le_mul_of_nonneg_left small (show 0 ≤ (b:ℝ)+1 by positivity)]
  have upper : D < 2*(2^n)*stageCount D := by
    change D < 2*(2^n)*Stage.ticks D
    exact_mod_cast w.lower
  have lower : 2^n*stageCount D ≤ D := by
    change 2^n*Stage.ticks D ≤ D
    exact_mod_cast w.upper
  have bound : b+1 < 2^n := by
    by_contra! h
    have le : 2*(2^n)*stageCount D ≤ 2*(b+1)*stageCount D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    exact (Nat.not_le_of_lt upper) (le.trans (by exact_mod_cast room))
  refine ⟨n,?_,by omega,enough,upper,lower⟩
  by_contra! h
  rw [show n = 0 by omega,pow_zero] at bound
  omega

theorem stage_capacity {D n r : ℕ} (upper : D < 2*(2^n)*stageCount D) (rd : r ≤ D) :
    r ≤ (2*stageCount D+1)*(2^n) := by
  calc
    _ ≤ 2*(2^n)*stageCount D := rd.trans upper.le
    _ = (2*stageCount D)*(2^n) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

end
end MultiTotal.Division
