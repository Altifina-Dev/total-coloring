import MultiDistribution.Budget

/-! The miss cost of an odd obstruction controls the number and total
expanded size of its groups. This puts the obstruction in the range of
the original cut comparisons. -/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical

variable {V E I C : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
  {G : Graph V E} {P : Layer G I} {Q : Copies P C} {R : Budget Q}
  {Z : Cells Q} {J : Finset I} {X : Finset V}

theorem Located.small (h : Located Q J X) (fits : R.Fits) :
    cut G Q.H (P.reps J ∪ X) / P.k ≤ 1.02 := by
  have n : (100:ℝ) ≤ P.n := by exact_mod_cast fits.copies
  have rate : (0.99:ℝ) ≤ 1 - 1 / (P.n:ℝ) := by
    have le := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 100) n
    linarith only [le]
  have cn : 0 ≤ cut G Q.H (P.reps J ∪ X) / P.k :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have pay : 0.99 * (cut G Q.H (P.reps J ∪ X) / P.k) ≤ P.r * cut G Q.H (P.reps J ∪ X) := by
    rw [r,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right rate cn
  have vn : 0 ≤ P.volume J := by unfold volume; positivity
  have xn : 0 ≤ (X.card:ℝ)/P.n := by positivity
  linarith only [h.cheap,pay,vn,xn]

variable [Fintype I]

theorem Comparison.volume_bound (compare : Comparison Z R) (base : P.Base) (J : Finset I) :
    (J.card:ℝ) / (2 * P.μ) ≤ P.volume J := by
  have dp : 0 < (P.D:ℝ) := Nat.cast_pos.mpr base.dp
  rw [volume,le_div_iff₀ dp,div_mul_eq_mul_div,mul_div_assoc,Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := J) (fun i _ => compare.size i))

theorem Located.low (h : Located Q J X) (base : P.Base) (compare : Comparison Z R) :
    1 / (2 * (P.μ:ℝ)) ≤ P.volume J := by
  have one : (1:ℝ) ≤ J.card := by exact_mod_cast (card_pos.mpr h.group)
  exact (div_le_div_of_nonneg_right one (by positivity)).trans (compare.volume_bound base J)

theorem Located.region (h : Located Q J X) (base : P.Base) (fits : R.Fits)
    (compare : Comparison Z R) : Region Q J X := by
  have dp : 0 < (P.D:ℝ) := Nat.cast_pos.mpr base.dp
  have mp : 0 < (P.μ:ℝ) := Nat.cast_pos.mpr base.mp
  have dn : (P.D:ℝ) ≤ P.n := Nat.cast_le.mpr fits.order
  have weight : 0 ≤ P.r * cut G Q.H (P.reps J ∪ X) :=
    mul_nonneg base.rate_nn (Nat.cast_nonneg _)
  have vn : 0 ≤ P.volume J := by unfold volume; positivity
  have xn : 0 ≤ (X.card:ℝ)/P.n := by positivity
  refine ⟨h.group,?_,?_,h.regular,h.outside,h.copy⟩
  · have below : P.volume J < 1 := by linarith only [h.cheap,weight,vn,xn]
    have few := (div_lt_one (by positivity : 0 < 2 * (P.μ:ℝ))).mp
      ((compare.volume_bound base J).trans_lt below)
    have lt : J.card < 2 * P.μ := by exact_mod_cast few
    omega
  · have le : ((∑ i ∈ J, P.size i:ℕ):ℝ) / P.n ≤ P.volume J :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) dp dn
    have below : ((X.card + ∑ i ∈ J, P.size i:ℕ):ℝ) / P.n < 1 := by
      rw [Nat.cast_add,add_div]
      linarith only [h.cheap,weight,vn,le]
    exact Nat.le_of_lt (Nat.cast_lt.mp ((div_lt_one (dp.trans_le dn)).mp below))

end MultiTotal.Distribution.Layer
