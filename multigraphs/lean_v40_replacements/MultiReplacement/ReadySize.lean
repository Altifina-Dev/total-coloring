import MultiSide.Plain

/-! The two parts of a fixed-multiplicity core can differ by
twice the usual size tolerance. The smallness assumed in the
attachment scale still leaves room for all representatives. -/

namespace MultiTotal.Replacement

open MultiTotal.Group

variable {b s p d : ℕ} {θ γ η : ℝ} (sc : Attach.Scale p d θ γ η)

include sc

theorem count_bound (mass : (b:ℝ) ≤ 2*η*d^2) (size : (s:ℝ) ≤ 2*η*d) :
    (count b p s:ℝ) + 1 ≤ Side.limit d γ η := by
  have pos : 0 < (p:ℝ) := by linarith only [sc.large,sc.pal]
  have zero : ((0:ℕ):ℝ) ≤ η*d := by
    rw [Nat.cast_zero]
    exact mul_nonneg sc.en (Nat.cast_nonneg _)
  have old := count_estimate sc.gp sc.en pos sc.pal mass zero
  have root : Real.sqrt η ≤ 1/1000 := by
    have gg : γ^2 ≤ 1 := pow_le_one₀ sc.gp.le sc.gl
    linarith only [tiny_root sc.tiny,gg]
  have small : 1000*η ≤ Real.sqrt η := by
    have z := mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg η)
    rw [← sq,Real.sq_sqrt sc.en] at z
    linarith only [z]
  have a := div_le_div_of_nonneg_right small sc.gp.le
  have r : Real.sqrt η ≤ Real.sqrt η/γ :=
    (le_div_iff₀ sc.gp).mpr (mul_le_of_le_one_right (Real.sqrt_nonneg η) sc.gl)
  have rate : 2000*η/γ + 2000*Real.sqrt η + 3003*η ≤ 5000*Real.sqrt η/γ := by
    rw [mul_div_assoc] at a
    rw [mul_div_assoc 2000 η γ,mul_div_assoc 5000 (Real.sqrt η) γ]
    linarith only [a,r,small,Real.sqrt_nonneg η]
  have eq : count b p s = count b p 0 + 1001*s := by simp [count]
  rw [eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Side.limit,← div_mul_eq_mul_div]
  linarith only [old,size,mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α := ℝ) d)]

theorem count_size (mass : (b:ℝ) ≤ 2*η*d^2) (size : (s:ℝ) ≤ 2*η*d) :
    100 * count b p s ≤ p := by
  have cost : 5000*Real.sqrt η/γ ≤ γ/200 := by
    apply (div_le_iff₀ sc.gp).mpr
    linarith only [tiny_root sc.tiny]
  have bound := count_bound sc mass size
  rw [Side.limit,← div_mul_eq_mul_div] at bound
  have le : 100 * (count b p s:ℝ) ≤ p := by
    linarith only [bound,mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α := ℝ) d),
      sc.large,sc.pal]
  exact_mod_cast le

end MultiTotal.Replacement
