import TotalColoring.ContactLoss
import TotalColoring.ContactDeletionLocal
import TotalColoring.ContactJoint
import TotalColoring.ContactSmall

/-! Locality and total loss when the contact test is added to the
earlier deletions. The small-contact event reads the original selections. -/

namespace TotalColoring.Selection.ContactData

open Finset
open scoped Classical
noncomputable section

variable {P V S Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z]
    [Fintype C] [DecidableEq C] {R : ℕ} (D : ContactData P V C S)
    (W : VacancyData P Z C R) {B : BitTable P R} (K : P → Run P R → Prop)

def tests (i : C × S) := univ.filter (fun p => D.charge i.1 i.2 D.t p ≠ 0)

def smallBad (i : C × S) (x : Run P R) :=
  D.ν / 2 < D.load (fun p y => W.schedule.selected R y p) i.1 i.2 D.t x

theorem small_reads (i : C × S) :
    W.schedule.Reads R (D.tests i) (D.smallBad W i) := by
  intro x y he
  unfold smallBad load
  have cmp (p : P) :
      (if W.schedule.selected R x p then D.charge i.1 i.2 D.t p else 0) =
      (if W.schedule.selected R y p then D.charge i.1 i.2 D.t p else 0) := by
    by_cases h : D.charge i.1 i.2 D.t p = 0
    · simp [h]
    · simp only [(he p (mem_filter.mpr ⟨mem_univ _, h⟩)).2.1 R le_rfl]
  exact iff_of_eq (congrArg (fun z => D.ν / 2 < z) (sum_congr rfl fun p _ => cmp p))

private theorem split_loss (μ : Law (Run P R)) (p : P) :
    μ.prob (fun x => W.schedule.selected R x p ∧ ¬ D.joint W K p x) ≤
      μ.prob (fun x => W.schedule.selected R x p ∧ ¬ K p x) +
      μ.prob (fun x => W.schedule.selected R x p ∧
        ¬ D.keep (fun q y => W.schedule.selected R y q) p x) := by
  unfold Law.prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have h := μ.nonneg x hx
  by_cases a : W.schedule.selected R x p
  · by_cases b : K p x <;>
      by_cases c : D.keep (fun q y => W.schedule.selected R y q) p x <;>
      simp [joint, a, b, c, h]
  · simp [joint, a]

variable [Fintype S]

theorem vertex_loss (hB : W.process.recipe.calibrated B) (v : Z) {b : ℝ}
    (base : ∑ p ∈ W.graph.incident v, B.source.law.prob
      (fun x => W.schedule.selected R x p ∧ ¬ K p x) ≤ b)
    (rows : ∀ v, ∑ s, D.weight s v ≤ 1)
    (tails : ∀ p, D.ForcedTail W (fun q y => W.schedule.selected R y q) B p) :
    ∑ p ∈ W.graph.incident v, B.source.law.prob
      (fun x => W.schedule.selected R x p ∧ ¬ D.joint W K p x) ≤ b + W.epsilon / 50 := by
  have mass : ∑ p ∈ W.graph.incident v, W.weight p ≤ W.degree := by
    refine le_trans (W.graph.incident_mass W.weight (fun p => (W.weights p).1) W.rows v) ?_
    rw [mul_one]
    exact W.colours
  refine (sum_le_sum (fun p _ => D.split_loss W K B.source.law p)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add base (D.calibrated_set W _ hB (fun _ _ h => h) _ mass
    (fun _ _ v _ => rows v) (fun p _ => tails p))

end
end TotalColoring.Selection.ContactData
