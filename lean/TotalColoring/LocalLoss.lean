import TotalColoring.ScreenLoss
import TotalColoring.SelectionLocalOutcome

/-! Locality and total loss of the two random deletion tests for
a calibrated path process. -/

namespace TotalColoring.Oriented.System.Zones

open Finset Selection
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {S : Finset V} {n R : ℕ} {T τ b : ℝ} {D : System C S n T τ}
    (Z : D.Zones b) (W : VacancyData (Trial V C n) (Site V C n) C R)

def kept (q : Trial V C n) (x : Run (Trial V C n) R) := Z.survives W.schedule R x q

def inspect (q : Trial V C n) := insert q (encounters q ∪ Z.sameEnd q)

theorem retained : W.Retained (Z.kept W) :=
  fun _ _ h => h.1.1

theorem reads (q : Trial V C n) : W.schedule.Reads R (Z.inspect q) (Z.kept W q) := by
  intro x y eq
  have cmp (p) (hp : p ∈ Z.inspect q) := (eq p hp).2.1 R le_rfl
  have count : ((Z.sameEnd q).erase q).filter (W.schedule.selected R x) =
      ((Z.sameEnd q).erase q).filter (W.schedule.selected R y) := by
    refine filter_congr fun p hp => ?_
    exact cmp p (mem_insert_of_mem (mem_union_right _ (mem_erase.mp hp).2))
  unfold kept survives Schedule.screened Schedule.collisionFree
  rw [count, cmp q (mem_insert_self _ _)]
  refine and_congr_left fun _ => and_congr_right fun _ => forall_congr' fun p =>
    forall_congr' fun hp => forall_congr' fun _ => not_congr ?_
  exact cmp p (mem_insert_of_mem (mem_union_left _ hp))

theorem lost_eq (B : BitTable (Trial V C n) R) (q : Trial V C n) :
    B.source.law.prob (fun x => W.schedule.selected R x q ∧ ¬Z.kept W q x) =
    B.source.law.prob (fun x => W.schedule.selected R x q) -
      B.source.law.prob (fun x => Z.kept W q x) := by
  unfold Law.prob
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases kept : Z.kept W q x
  · simp [kept, Z.retained W q x kept]
  · simp [kept]

theorem calibrated_loss (B : BitTable (Trial V C n) R) (hB : W.process.recipe.calibrated B)
    (dom : ∀ q, W.weight q ≤ full S D.weights q)
    (U : Finset (Trial V C n)) {z : ℝ} (nonneg : 0 ≤ D.interaction + b)
    (bound : ∑ q ∈ U, full S D.weights q ≤ z) :
    ∑ q ∈ U, B.source.law.prob (fun x => W.schedule.selected R x q ∧ ¬Z.kept W q x) ≤
      W.budgetConstant / W.degree * z * (W.budgetConstant / W.degree * (D.interaction + b)) := by
  have pos : 0 ≤ W.budgetConstant := by unfold VacancyData.budgetConstant lambdaBeta; positivity
  have rate (q : Trial V C n) : B.source.openRate W.schedule q ≤
      W.budgetConstant / W.degree * full S D.weights q := by
    have h := W.trial_bounds hB (n := R) le_rfl q
    rw [div_mul_eq_mul_div]
    exact (h.1.trans h.2).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dom q) pos) W.positive.le)
  simp only [Z.lost_eq W B, sum_sub_distrib]
  exact Z.loss B.source W.schedule R (div_nonneg pos W.positive.le) rate U nonneg bound

end
end TotalColoring.Oriented.System.Zones
