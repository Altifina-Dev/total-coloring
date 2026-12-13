import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Integer discrepancies in an interval of length two. With
both signs present every term has magnitude at most one. In the
one-sided case the strict bound on the total forces a zero. -/

namespace TotalColoring.Kempe

open Finset

variable {C : Type} [Fintype C]

theorem interval (v : C → ℕ) (u : ℕ)
    (bound : ∀ a b, v a ≤ v b + 2)
    (small : |∑ c, ((v c : ℝ) - u)| < Fintype.card C) :
    (∀ a, |(v a : ℝ) - u| ≤ 2) ∧
    ∑ c, |(v c : ℝ) - u| ≤ Fintype.card C := by
  by_cases mixed : (∃ i, v i < u) ∧ ∃ j, u < v j
  · obtain ⟨⟨i, hi⟩, j, hj⟩ := mixed
    have unit (a : C) : |(v a : ℝ) - u| ≤ 1 := by
      have l : u ≤ v a + 1 := by have := bound j a; omega
      have h : v a ≤ u + 1 := by have := bound a i; omega
      have x : (u : ℝ) ≤ v a + 1 := by exact_mod_cast l
      have y : (v a : ℝ) ≤ u + 1 := by exact_mod_cast h
      exact abs_le.mpr ⟨by linarith only [x], by linarith only [y]⟩
    refine ⟨fun a => (unit a).trans (by norm_num), ?_⟩
    simpa only [sum_const, nsmul_eq_mul, mul_one, card_univ] using
      sum_le_sum (s := univ) (fun a _ => unit a)
  have total : ∑ c, |(v c : ℝ) - u| < Fintype.card C := by
    rcases not_and_or.mp mixed with left | right
    · have eq (a : C) := abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr
        (le_of_not_gt (not_exists.mp left a))))
      simp_rw [eq]
      exact (le_abs_self _).trans_lt small
    · have eq (a : C) := abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le (α := ℝ) |>.mpr
        (le_of_not_gt (not_exists.mp right a))))
      simp_rw [eq]
      rw [sum_neg_distrib]
      exact (neg_le_abs _).trans_lt small
  obtain ⟨i, hi⟩ : ∃ i, v i = u := by
    by_contra! h
    have unit (a : C) : 1 ≤ |(v a : ℝ) - u| := by
      rcases lt_or_gt_of_ne (h a) with l | l
      · have : (v a : ℝ) + 1 ≤ u := by exact_mod_cast l
        exact le_trans (by linarith only [this]) (neg_le_abs _)
      · have : (u : ℝ) + 1 ≤ v a := by exact_mod_cast l
        exact le_trans (by linarith only [this]) (le_abs_self _)
    have le := sum_le_sum (s := univ) (fun a _ => unit a)
    rw [sum_const, nsmul_eq_mul, mul_one, card_univ] at le
    exact total.not_ge le
  refine ⟨fun a => ?_, total.le⟩
  subst u
  have x : (v i : ℝ) ≤ v a + 2 := by exact_mod_cast bound i a
  have y : (v a : ℝ) ≤ v i + 2 := by exact_mod_cast bound a i
  exact abs_le.mpr ⟨by linarith only [x], by linarith only [y]⟩

end TotalColoring.Kempe
