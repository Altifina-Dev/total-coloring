import TotalColoring.ContactForcedRates
import TotalColoring.ScoreMoments

/-!
# Reach from the path of a forced trial

A live link of length at most n can be padded to a walk of length n
with closed neighbourhoods. Its endpoint is counted only once, even
if several walks reach it. Apply the first moment with one root.
-/

namespace TotalColoring.Selection.VacancyData

open Finset RouteCount
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P]

private theorem reach_le_starts (adj : Row P) (live : P → Prop) (n : ℕ) (p : P) :
    (∑ q, if Link adj live n p q then (1 : ℝ) else 0) ≤
      starts live (List.replicate n (fun q => insert q (adj q)))
        (fun q => if q = p then 1 else 0) := by
  let L : List (Row P) := List.replicate n (fun q => insert q (adj q))
  rw [starts, sum_eq_single (f := fun q =>
    if live q then (if q = p then 1 else 0) * walk live L q else 0) p]
  · by_cases hp : live p
    · simp only [hp, ite_true, one_mul]
      have h := endpoints_le_walk live L [] p
      rw [List.append_nil] at h
      refine le_trans ?_ h
      apply sum_le_sum
      intro q _
      by_cases link : Link adj live n p q
      · have tail : follows live [] q q := by simp [follows]
        have path : follows live L p q := by
          simpa only [L, List.append_nil] using follows_link link tail
        simp [link, path, walk]
      · by_cases path : follows live L p q <;> simp [link, walk, path]
    · have no (q : P) : ¬ Link adj live n p q := fun h => hp h.source
      simp [hp, no]
  · intro q _ ne
    simp [ne]
  · simp

variable [DecidableEq Z] [DecidableEq C] [Fintype C] {R : ℕ}
  (W : VacancyData P Z C R) {B : BitTable P R}

theorem force_reach (hB : W.process.recipe.calibrated B) (p : P) (i : Fin R) (n : ℕ) :
    (B.force p i).source.copies.avg (fun z => ∑ q,
      if Link W.schedule.adj (W.schedule.either z) n p q then (1 : ℝ) else 0) ≤
        (2 + (n + 1 : ℝ)) * (12 * W.budgetConstant + 2 + (n + 1 : ℝ)) ^ n := by
  let D := (B.force p i).source
  let w (q : P) : ℝ := if q = p then 1 else 0
  let row : Row P := fun q => insert q (W.schedule.adj q)
  let L := List.replicate n row
  have hw (q : P) : 0 ≤ w q := by unfold w; split <;> simp
  have cap (q : P) : w q ≤ 1 := by unfold w; split <;> simp
  have root : ∑ q, w q * D.pairRate W.schedule q ≤ 2 := by
    have unit : D.openRate W.schedule p ≤ 1 := by
      unfold Source.openRate
      refine le_trans ?_ (D.total p).le
      exact sum_le_sum fun a _ => by split <;> first | exact le_rfl | exact D.nonneg p a
    simp only [w, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    linarith only [unit, (D.pair_bounds W.schedule p).2]
  have budget (N : Row P) (hN : N ∈ L) (x : P) :
      ∑ q ∈ N x, D.pairRate W.schedule q ≤ 12 * W.budgetConstant + 2 := by
    rw [(List.mem_replicate.mp hN).2]
    exact W.force_closed_budget hB p i x
  have nn := W.budget_nn
  have pay := uniform D W.schedule (n + 1)
    (by positivity : 0 ≤ 12 * W.budgetConstant + 2) L budget
  have moment := pay.moment w hw cap (by norm_num : (0 : ℝ) ≤ 2) root 1 (by simp [L])
  refine (D.copies.avg_le (fun z => reach_le_starts W.schedule.adj
    (W.schedule.either z) n p)).trans ?_
  simpa only [L, row, w, pow_one, List.length_replicate, Nat.cast_add, Nat.cast_one] using moment

end
end TotalColoring.Selection.VacancyData
