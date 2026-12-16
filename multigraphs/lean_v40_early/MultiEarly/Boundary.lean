import MultiTotal.Basic
import MultiTransition.LogPowers

/-! Boundary hits after the two simultaneous switches. A vertex counts
once if its color has at least one incident name in the prescribed set.
Only a changed star can alter this indicator. -/

namespace MultiTotal.Shortcut

open Finset Filter
open scoped Classical
noncomputable section

variable {V E C : Type} [DecidableEq E]

def boundaryHits (G : Graph V E) (F U : Finset E) (P : Finset V) : ℝ :=
  ((P.filter fun v => (G.star (U ∩ F) v).Nonempty).card:ℝ)

variable (G : Graph V E) (F : Finset E) (P : Finset V)

theorem boundary_change (U Y : Finset E) :
    |boundaryHits G F Y P - boundaryHits G F U P| ≤
      ((P.filter fun v => G.star Y v ≠ G.star U v).card : ℝ) := by
  have mask (W : Finset E) (v : V) : G.star (W ∩ F) v = G.star W v ∩ F := by
    ext e
    simp only [Graph.mem_star,mem_inter,and_right_comm]
  simp only [boundaryHits,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro v _
  by_cases eq : G.star Y v = G.star U v
  · rw [mask,mask,eq,sub_self,abs_zero]
    simp
  rw [ite_eq_left eq]
  split_ifs <;> norm_num

variable {U Y' : C → Finset E} {d : ℕ} {cap γ target : ℝ}
    (changed : ∀ c, ((P.filter fun v => G.star (Y' c) v ≠ G.star (U c) v).card : ℝ)
      ≤ 2*(d:ℝ)^((7:ℝ)/8))

include changed

theorem boundary_each
    (old : ∀ c, boundaryHits G F (U c) P ≤ cap + (d:ℝ)^((7:ℝ)/8)) :
    ∀ c, boundaryHits G F (Y' c) P ≤ 3*(d:ℝ)^((7:ℝ)/8) + cap := by
  intro c
  have step := (boundary_change G F P (U c) (Y' c)).trans (changed c)
  linarith only [(abs_le.mp step).2,old c]

variable [Fintype C]

theorem boundary_shift (rd : Fintype.card C ≤ d) :
    |(∑ c, boundaryHits G F (Y' c) P) - ∑ c, boundaryHits G F (U c) P| ≤
      d*(2*(d:ℝ)^((7:ℝ)/8)) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ =>
    (boundary_change G F P (U c) (Y' c)).trans (changed c)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rd) (by positivity)

theorem boundary_total (rd : Fintype.card C ≤ d)
    (scale : d*(2*(d:ℝ)^((7:ℝ)/8)) + (2300+8200/γ)*d ≤ (d:ℝ)^((19:ℝ)/10))
    (old : |(∑ c, boundaryHits G F (U c) P) - target| ≤ (2300+8200/γ)*d) :
    |(∑ c, boundaryHits G F (Y' c) P) - target| ≤ (d:ℝ)^((19:ℝ)/10) := by
  refine le_trans ?_ ((add_le_add (boundary_shift G F P changed rd) old).trans scale)
  exact abs_sub_le _ _ _

omit changed in
theorem boundary_scale (gp : 0 < γ) :
    ∀ᶠ d : ℕ in atTop,
      d*(2*(d:ℝ)^((7:ℝ)/8)) + (2300+8200/γ)*d ≤ (d:ℝ)^((19:ℝ)/10) := by
  filter_upwards [eventually_ge_atTop 1,
    Transition.fixed_cost (a := 1+7/8) (b := 19/10) (C := 2) (ε := 1/2)
      (by norm_num) (by norm_num) (by norm_num),
    Transition.fixed_cost (a := 1) (b := 19/10) (C := 2300+8200/γ) (ε := 1/2)
      (by norm_num) (by positivity) (by norm_num)] with d one shift old
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  rw [Real.rpow_add dp,Real.rpow_one] at shift
  rw [Real.rpow_one] at old
  linarith only [shift,old]

end
end MultiTotal.Shortcut
