import MultiSplit.SignKernel
import MultiSplit.SignStep
import Mathlib.Tactic.Ring

/-!
# Weighted signing for the path columns in Lemma 14.2

The induction bounds displacement from any starting point in the box.
At a heavy row the first move contributes zero. At a light row the
entire displacement is bounded by twice the remaining weight.
-/

namespace MultiTotal.Division

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {k : ℝ}

private theorem light (w : J → ℝ) (F : Finset J) (x f : J → ℝ)
    (box : ∀ j ∈ F, |x j| < 1) (signed : ∀ j, |f j| = 1)
    (fixed : ∀ j ∉ F, f j = x j) (low : ∑ j ∈ F, |w j| ≤ k) :
    |∑ j, w j * (f j - x j)| ≤ 2*k := by
  rw [← sum_subset (subset_univ F) (fun j _ hj => by rw [fixed j hj,sub_self,mul_zero])]
  calc
    _ ≤ ∑ j ∈ F, |w j * (f j - x j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ F, 2 * |w j| := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul,mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_sub _ _).trans (by linarith only [signed j,box j hj])
    _ ≤ 2*k := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left low (by norm_num)

private theorem roundBox (a : I → J → ℝ) (kn : 0 ≤ k) (sparse : ∀ j, ∑ i, |a i j| ≤ k)
    (F : Finset J) (x : J → ℝ) (box : ∀ j ∈ F, |x j| < 1) (ends : ∀ j ∉ F, |x j| = 1) :
    ∃ f : J → ℝ, (∀ j, |f j| = 1) ∧ (∀ j ∉ F, f j = x j) ∧
      ∀ i, |∑ j, a i j * (f j - x j)| ≤ 2*k := by
  induction F using Finset.strongInductionOn generalizing x with
  | _ F ih =>
    by_cases live : F.Nonempty
    case neg =>
      refine ⟨x,fun j => ends j (fun hj => live ⟨j,hj⟩),fun _ _ => rfl,fun _ => ?_⟩
      simpa only [sub_self,mul_zero,sum_const_zero,abs_zero] using
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) kn)
    obtain ⟨d,nz,off,ker⟩ := direction a kn sparse F live
    obtain ⟨t,valid,m,hm,newEnd⟩ := advance F x d box nz
    let y j := x j + t*d j
    let S := F.filter fun j => |y j| < 1
    have smaller : S ⊂ F :=
      ⟨filter_subset _ _,fun h => (mem_filter.mp (h hm)).2.ne newEnd⟩
    have old (j : J) (hj : j ∉ F) : y j = x j := by simp [y,off j hj]
    have frozen (j : J) (hj : j ∉ S) : |y j| = 1 := by
      by_cases mem : j ∈ F
      · exact le_antisymm (valid j mem) (le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem,h⟩))
      · rw [old j mem]
        exact ends j mem
    obtain ⟨f,signed,unchanged,bound⟩ :=
      ih S smaller y (fun _ hj => (mem_filter.mp hj).2) frozen
    have fixed (j : J) (hj : j ∉ F) : f j = x j :=
      (unchanged j (fun h => hj (smaller.1 h))).trans (old j hj)
    refine ⟨f,signed,fixed,fun i => ?_⟩
    by_cases heavy : k < ∑ j ∈ F, |a i j|
    · have move : (∑ j, a i j * (f j - x j)) =
          (∑ j, a i j * (f j - y j)) + t * (∑ j, a i j * d j) := by
        rw [mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        dsimp only [y]
        ring
      rw [move,ker i heavy,mul_zero,add_zero]
      exact bound i
    · exact light (a i) F x f box signed fixed (le_of_not_gt heavy)

/-- If every column has total absolute weight at most k, one choice of
signs gives every row discrepancy at most 2k. -/
theorem signs (a : I → J → ℝ) {k : ℝ} (kn : 0 ≤ k) (sparse : ∀ j, ∑ i, |a i j| ≤ k) :
    ∃ f : J → ℝ, (∀ j, f j = 1 ∨ f j = -1) ∧ ∀ i, |∑ j, a i j * f j| ≤ 2*k := by
  obtain ⟨f,signed,_,bound⟩ := roundBox a kn sparse univ (fun _ => 0) (by simp) (by simp)
  refine ⟨f,fun j => ?_,fun i => by simpa only [sub_zero] using bound i⟩
  rcases le_total 0 (f j) with h | h
  · exact .inl ((abs_of_nonneg h).symm.trans (signed j))
  · exact .inr (by linarith only [abs_of_nonpos h,signed j])

end MultiTotal.Division
