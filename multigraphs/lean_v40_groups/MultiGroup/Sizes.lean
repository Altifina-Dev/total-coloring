import MultiGroup.Counts
import Mathlib.Tactic.Ring

/-! The representative counts use at most one hundredth of the
late palette. The same threshold works for every small part. -/

namespace MultiTotal.Group
noncomputable section

variable {b p s d : ℕ} {γ η : ℝ}

theorem count_estimate (gp : 0 < γ) (en : 0 ≤ η) (pp : 0 < (p:ℝ))
    (pal : γ*d ≤ p) (bb : (b:ℝ) ≤ 2*η*d^2) (ss : (s:ℝ) ≤ η*d) :
    (count b p s : ℝ) ≤ 1001 + (2000*η/γ + 2000*Real.sqrt η + 1001*η)*d := by
  have div : (b:ℝ)/p ≤ 2*η/γ*d := by
    refine (div_le_iff₀ pp).mpr (bb.trans ?_)
    calc
      2*η*(d:ℝ)^2 = (2*η/γ*γ)*(d:ℝ)^2 := by rw [div_mul_cancel₀ _ gp.ne']
      _ = 2*η/γ*d*(γ*d) := by ring
      _ ≤ 2*η/γ*d*p := mul_le_mul_of_nonneg_left pal (by positivity)
  have root : Real.sqrt (2*(b:ℝ)) ≤ 2*Real.sqrt η*d := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,Real.sq_sqrt en]
    linarith only [bb]
  have ceil := Nat.ceil_lt_add_one
    (show 0 ≤ 1000*(1 + (b:ℝ)/p + Real.sqrt (2*(b:ℝ))) by positivity)
  rw [count,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc 2000 η γ]
  rw [mul_div_assoc 2 η γ] at div
  linarith only [ceil,div,root,ss]

theorem tiny_root (tiny : η ≤ γ^4/10^12) : Real.sqrt η ≤ γ^2/10^6 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, tiny.trans_eq (by ring)⟩

theorem count_rate (gp : 0 < γ) (gl : γ ≤ 1) (en : 0 ≤ η) (tiny : η ≤ γ^4/10^12) :
    2000*η/γ + 2000*Real.sqrt η + 1001*η ≤ 5000*Real.sqrt η/γ := by
  have g2 : γ^2 ≤ 1 := pow_le_one₀ gp.le gl
  have r : Real.sqrt η ≤ 1/1000 := by linarith only [tiny_root tiny,g2]
  have paid := mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg η)
  have le : η ≤ Real.sqrt η := by
    nlinarith only [paid,Real.sq_sqrt en,Real.sqrt_nonneg η]
  have large : 1001*η ≤ 1000*Real.sqrt η := by
    nlinarith only [paid,Real.sq_sqrt en,Real.sqrt_nonneg η]
  have a : η/γ ≤ Real.sqrt η/γ := div_le_div_of_nonneg_right le gp.le
  have b : Real.sqrt η ≤ Real.sqrt η/γ :=
    (le_div_iff₀ gp).mpr (mul_le_of_le_one_right (Real.sqrt_nonneg η) gl)
  rw [mul_div_assoc 2000 η γ,mul_div_assoc 5000 (Real.sqrt η) γ]
  linarith only [a,b,large]

theorem count_upper (gp : 0 < γ) (gl : γ ≤ 1) (en : 0 ≤ η) (tiny : η ≤ γ^4/10^12)
    (large : 200200 ≤ γ*d) (pal : γ*d ≤ p)
    (bb : (b:ℝ) ≤ 2*η*d^2) (ss : (s:ℝ) ≤ η*d) :
    100 * count b p s ≤ p := by
  have pp : 0 < (p:ℝ) := by linarith only [large,pal]
  have rate : 5000*Real.sqrt η/γ ≤ γ/200 := by
    apply (div_le_iff₀ gp).mpr
    linarith only [tiny_root tiny]
  have cost := mul_le_mul_of_nonneg_right ((count_rate gp gl en tiny).trans rate)
    (Nat.cast_nonneg (α := ℝ) d)
  have result : 100 * (count b p s : ℝ) ≤ p := by
    linarith only [count_estimate gp en pp pal bb ss,cost,large,pal]
  exact_mod_cast result

theorem count_threshold (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, 200200 ≤ γ*d := by
  refine ⟨⌈200200/γ⌉₊, fun d hd => ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ gp).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hd))

theorem side_sizes (s : ℤ) (gp : 0 < γ) (gl : γ ≤ 1)
    (en : 0 ≤ η) (tiny : η ≤ γ^4/10^12) (large : 200200 ≤ γ*d) (pal : γ*d ≤ p)
    (bb : (b:ℝ) ≤ 2*η*d^2) (ss : (s.natAbs:ℝ) ≤ η*d) :
    1000 ≤ leftCount b p s ∧ 1000 ≤ rightCount b p s ∧
    100 * leftCount b p s ≤ p ∧ 100 * rightCount b p s ≤ p := by
  have low := count_lower b p s.natAbs
  have high := count_upper gp gl en tiny large pal bb ss
  obtain ⟨_,mx,mn⟩ := side_counts b p s
  omega

end
end MultiTotal.Group
