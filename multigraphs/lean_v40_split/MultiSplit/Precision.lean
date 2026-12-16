import MultiTotalNext.RoundOrient
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
A finite family of linear forms incurs at most one unit of
error when the initial denominator dominates the total mass.
-/

namespace MultiTotal.Division

open Finset Factor
open scoped Classical

variable {W E T : Type}

theorem precision [Fintype T] (F : Finset E) (w : T → E → ℝ) :
    ∃ j : ℕ, ∀ i, ∑ e ∈ F, |w i e| ≤ (2:ℝ)^j := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (∑ i, ∑ e ∈ F, |w i e|)
    (show (1:ℝ) < 2 by norm_num)
  exact ⟨j,fun i => (single_le_sum (f := fun t => ∑ e ∈ F, |w t e|)
    (fun t _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)).trans hj.le⟩

theorem initial_error {j : ℕ} (F : Finset E) (p : ℝ) (w : E → ℝ) (f : E → ℕ)
    (bound : ∑ e ∈ F, |w e| ≤ (2:ℝ)^j)
    (near : ∀ e ∈ F, |(f e:ℝ) - 2^j * p| ≤ 1) :
    |(∑ e ∈ F, w e * (f e:ℝ)) / 2^j - p * ∑ e ∈ F, w e| ≤ 1 := by
  have pos : 0 < (2:ℝ)^j := by positivity
  have eq : (∑ e ∈ F, w e * (f e:ℝ)) / 2^j - p * ∑ e ∈ F, w e =
      (∑ e ∈ F, w e * ((f e:ℝ) - 2^j * p)) / 2^j := by
    rw [sum_div, mul_sum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun e _ => ?_
    field_simp
  rw [eq,abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans bound)
  intro e he
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (near e he)

end MultiTotal.Division
