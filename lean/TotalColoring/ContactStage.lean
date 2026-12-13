import TotalColoring.ContactRate
import TotalColoring.SelectionMoment

/-! The stage costs telescope along the elapsed times of the schedule. -/

namespace TotalColoring.Selection.VacancyData

open Finset

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R)

theorem stage_sum :
    (∑ j, W.sigma j / W.stage j) ≤ Real.log (1 / W.gamma) + 2 := by
  have step (i : Fin R) :
      timeSum W.sigma (i.val + 1) - timeSum W.sigma i.val = W.sigma i := by
    rw [timeSum, BitTable.earlier_step, sum_insert (by simp [earlier]), timeSum,
      add_sub_cancel_right]
  have mono (n : ℕ) (hn : n < R) : timeSum W.sigma n ≤ timeSum W.sigma (n + 1) := by
    apply sub_nonneg.mp
    exact (W.inc ⟨n, hn⟩).1.trans_eq (step ⟨n, hn⟩).symm
  have bound := sum_increments (timeSum W.sigma) R W.gamma_pos
    (by linarith only [W.gamma_eq, W.beta_le]) (by simp [timeSum, earlier]) mono (W.elapsed R).2
  rw [← Fin.sum_univ_eq_sum_range] at bound
  refine le_trans (le_of_eq ?_) bound
  exact sum_congr rfl fun i _ => congrArg (fun u => u / W.stage i) (step i).symm

theorem limit_sum (A : ℝ) (ha : 0 ≤ A) :
    (∑ j, 8 * W.sigma j * A / W.stage j) ≤ 8 * A * (Real.log (1 / W.gamma) + 2) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left W.stage_sum
    (show 0 ≤ 8 * A by positivity))
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end TotalColoring.Selection.VacancyData
