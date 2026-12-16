import MultiBalance.StripPainting
import MultiGroup.Sizes
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Averaging the late incidence counts. The palette type can be
arbitrary, which also allows a palette indexed by binary strings. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

theorem range_average {C : Type} [Fintype C] (f : C → ℝ)
    (close : ∀ i j, f i ≤ f j + 2) (i : C) :
    |f i - (∑ j, f j) / Fintype.card C| ≤ 2 := by
  have pos : (0:ℝ) < Fintype.card C := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have upper : (∑ j, f j) / Fintype.card C ≤ f i + 2 := by
    apply (div_le_iff₀ pos).mpr
    have le := sum_le_sum (s := univ) (fun j _ => close j i)
    rwa [sum_const,card_univ,nsmul_eq_mul,mul_comm] at le
  have lower : f i - 2 ≤ (∑ j, f j) / Fintype.card C := by
    apply (le_div_iff₀ pos).mpr
    have le := sum_le_sum (s := univ) (fun j _ => sub_le_iff_le_add.mpr (close i j))
    rwa [sum_const,card_univ,nsmul_eq_mul,mul_comm] at le
  rw [abs_le]
  constructor <;> linarith only [upper,lower]

/-- Divide the error in the total early incidences by the size of
the late palette. -/
theorem late_average {p r d : ℕ} {a b β γ : ℝ} (pos : 0 < (p:ℝ)) (gp : 0 < γ)
    (bn : 0 ≤ β) (pal : p+r = d+2) (low : γ*d ≤ p)
    (total : a + b = β * d^2)
    (early : |b - r*β*d| ≤ (d:ℝ)^((19:ℝ)/10)) :
    2 + a / p ≤ β*d + 2 + (d:ℝ)^((9:ℝ)/10) / γ := by
  have eq : (p:ℝ) + r = d + (2:ℝ) := by exact_mod_cast pal
  have base : a ≤ ((p:ℝ)-2)*β*d + (d:ℝ)^((19:ℝ)/10) := by
    linarith only [total,(abs_le.mp early).1,congrArg (fun t : ℝ => t * β * d) eq]
  have pay : (d:ℝ)^((19:ℝ)/10) ≤ (d:ℝ)^((9:ℝ)/10) / γ * p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
    rw [← mul_assoc,div_mul_cancel₀ _ gp.ne']
    rw [show (19:ℝ)/10 = 9/10+1 by norm_num,
      Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),Real.rpow_one]
  have le : a / p ≤ β*d + (d:ℝ)^((9:ℝ)/10) / γ := by
    apply (div_le_iff₀ pos).mpr
    linarith only [base,pay,mul_nonneg bn (Nat.cast_nonneg (α := ℝ) d)]
  linarith only [le]

/-- The palette bound on the number of representatives controls
one color even if an old edge has both ends among the representatives. -/
theorem late_representatives {p d b s : ℕ} {γ η : ℝ}
    (gp : 0 < γ) (gl : γ ≤ 1) (en : 0 ≤ η) (tiny : η ≤ γ^4/10^12)
    (pp : 0 < (p:ℝ)) (pal : γ*d ≤ p)
    (bb : (b:ℝ) ≤ 2*η*d^2) (ss : (s:ℝ) ≤ η*d) :
    (MultiTotal.Group.count b p s:ℝ) ≤ 1001 + 5000*Real.sqrt η*d/γ := by
  have bound := MultiTotal.Group.count_estimate gp en pp pal bb ss
  have rate := MultiTotal.Group.count_rate gp gl en tiny
  refine bound.trans ?_
  have m := mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α := ℝ) d)
  rw [div_mul_eq_mul_div] at m
  exact add_le_add le_rfl m

end
end MultiTotal.Graph
