import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! Move the free coordinates up to the first newly reached endpoint. -/

namespace MultiTotal.Division

open Finset
open scoped Classical

private theorem reach (x d : ℝ) (box : |x| < 1) (nz : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ |x + t*d| = 1 ∧ ∀ s, 0 ≤ s → s ≤ t → |x + s*d| ≤ 1 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp box
  rcases lt_or_gt_of_ne nz with h | h
  · let t := (-1-x)/d
    have eq : t*d = -1-x := div_mul_cancel₀ _ nz
    refine ⟨t,div_pos_of_neg_of_neg (sub_neg.mpr lo) h,?_,?_⟩
    · rw [show x + t*d = -1 by linarith only [eq],abs_neg,abs_one]
    · intro s hs ht
      exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonpos_right ht h.le,eq],
        by linarith only [mul_nonpos_of_nonneg_of_nonpos hs h.le,hi]⟩
  · let t := (1-x)/d
    have eq : t*d = 1-x := div_mul_cancel₀ _ nz
    refine ⟨t,div_pos (sub_pos.mpr hi) h,?_,?_⟩
    · rw [show x + t*d = 1 by linarith only [eq],abs_one]
    · intro s hs ht
      exact abs_le.mpr ⟨by linarith only [mul_nonneg hs h.le,lo],
        by linarith only [mul_le_mul_of_nonneg_right ht h.le,eq]⟩

theorem advance {J : Type} (F : Finset J) (x d : J → ℝ)
    (box : ∀ j ∈ F, |x j| < 1) (nz : ∃ j ∈ F, d j ≠ 0) :
    ∃ t : ℝ, (∀ j ∈ F, |x j + t*d j| ≤ 1) ∧ (∃ j ∈ F, |x j + t*d j| = 1) := by
  let B := F.filter fun j => d j ≠ 0
  have some : B.Nonempty := by
    obtain ⟨j,hj,h⟩ := nz
    exact ⟨j,mem_filter.mpr ⟨hj,h⟩⟩
  have each (j : J) (hj : j ∈ B) :=
    reach (x j) (d j) (box j (mem_filter.mp hj).1) (mem_filter.mp hj).2
  choose! t pos eq closed using each
  obtain ⟨m,hm,least⟩ := exists_min_image B t some
  refine ⟨t m,?_,m,(mem_filter.mp hm).1,eq m hm⟩
  intro j hj
  by_cases zero : d j = 0
  · rw [zero,mul_zero,add_zero]
    exact (box j hj).le
  have mem : j ∈ B := mem_filter.mpr ⟨hj,zero⟩
  exact closed j mem _ (pos m hm).le (least j mem)

end MultiTotal.Division
