import TotalColoring.ContactForce

/-! The projection of a run to the trial bits of a fixed round has the
product Bernoulli law. The identity holds for any real function of
these bits, including when some of the rates are zero or one. -/

namespace TotalColoring.Selection.BitTable

open Finset
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {R : ℕ} (B : BitTable P R) (i : Fin R)

theorem trial_fiber (y : P → Bool) :
    B.source.law.prob (fun x => (fun p => (x p).1 i) = y) =
      (bernoulli (fun p => B.rate p i) (fun p => B.hrate p i)).mass y := by
  let E (p : P) (a : PathRecord R) := a.1 i = y p
  have eq : (fun x : Run P R => (fun p => (x p).1 i) = y) = (fun x => ∀ p, E p (x p)) := by
    funext x
    exact propext funext_iff
  rw [eq, records_independent]
  change _ = ∏ p, bitMass (B.rate p i) (y p)
  apply prod_congr rfl
  intro p _
  unfold E
  cases y p
  · simpa [pattern, bitMass] using B.record_pattern p ∅ {i} ∅ ∅ (by simp) (by simp)
  · exact B.record_trial p i

theorem trial_avg (f : (P → Bool) → ℝ) :
    B.source.law.avg (fun x => f (fun p => (x p).1 i)) =
      (bernoulli (fun p => B.rate p i) (fun p => B.hrate p i)).avg f := by
  calc
    _ = ∑ y : P → Bool, B.source.law.prob (fun x => (fun p => (x p).1 i) = y) * f y := by
      unfold Law.avg Law.prob
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_eq_single (fun p => (x p).1 i)]
      · simp
      · intro y _ ne
        rw [ite_eq_right ne.symm, zero_mul]
      · simp
    _ = _ := sum_congr rfl fun y _ => congrArg (fun t => t * f y) (B.trial_fiber i y)

end
end TotalColoring.Selection.BitTable
