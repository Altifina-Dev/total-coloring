import TotalColoring.SelectionLocalSource
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic

/-! Section 7, Step 4. Each transfer has a law on the common set of
outcomes. The probabilities of hit events factor over distinct starts. -/

namespace TotalColoring.FlowChoice

open Finset Selection
open scoped Classical

variable {I A : Type} [Fintype A] (D : Source I A)

noncomputable def chance (i : I) (F : A → Prop) : ℝ :=
  ∑ a, if F a then D.atom i a else 0

theorem chance_nn (i : I) (F : A → Prop) : 0 ≤ chance D i F := by
  apply sum_nonneg
  intro a _
  split
  · exact D.nonneg i a
  · exact le_rfl

theorem avg_bound (i : I) (F : A → ℝ) {p : ℝ}
    (bound : ∀ a, 0 < D.atom i a → F a ≤ p) :
    ∑ a, D.atom i a * F a ≤ p := by
  calc
    _ ≤ ∑ a, D.atom i a * p := by
      apply sum_le_sum
      intro a _
      rcases (D.nonneg i a).eq_or_lt with zero | pos
      · rw [← zero, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (bound a pos) pos.le
    _ = p := by rw [← sum_mul, D.total, one_mul]

variable [Fintype I] [DecidableEq I]

theorem all_hits (H : I → A → Prop) (S : Finset I) :
    D.law.prob (fun x => ∀ i ∈ S, H i (x i)) = ∏ i ∈ S, chance D i (H i) := by
  let m (i : I) (a : A) := if i ∈ S → H i a then D.atom i a else 0
  calc
    _ = ∑ x : I → A, ∏ i, m i (x i) := by
      unfold Law.prob Source.law
      dsimp only
      apply sum_congr rfl
      intro x _
      by_cases good : ∀ i ∈ S, H i (x i)
      · rw [ite_eq_left good]
        exact prod_congr rfl fun i _ => (ite_eq_left (good i)).symm
      · rw [ite_eq_right good]
        push Not at good
        obtain ⟨i, hi, miss⟩ := good
        exact (prod_eq_zero (mem_univ i) (show m i (x i) = 0 by simp [m, hi, miss])).symm
    _ = ∏ i, ∑ a, m i a := (Fintype.prod_sum (κ := fun _ => A) m).symm
    _ = ∏ i, if i ∈ S then chance D i (H i) else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [m, hi, chance, D.total]
    _ = _ := by rw [prod_ite_mem, univ_inter]

theorem one_hit (i : I) (F : A → Prop) :
    D.law.prob (fun x => F (x i)) = chance D i F := by
  simpa using all_hits D (fun _ => F) {i}

theorem two_hits (i j : I) (ne : i ≠ j) (C : A → A → Prop) :
    D.law.prob (fun x => C (x i) (x j)) ≤ ∑ a, D.atom i a * chance D j (C a) := by
  have dep (r : I) (P : A → Prop) : Depends {r} (fun x => P (x r)) :=
    fun _ _ eq => iff_of_eq (congrArg P (eq r (mem_singleton_self _)))
  refine (D.law.finite_cover _ univ (fun a x => x i = a ∧ C a (x j))
    (fun x hit => ⟨x i, mem_univ _, rfl, hit⟩)).trans ?_
  apply sum_le_sum
  intro a _
  rw [D.independent (dep i (fun v => v = a)) (dep j (C a))
    (by simpa using ne : Disjoint ({i} : Finset I) {j}),
    one_hit D i (fun v => v = a), one_hit D j (C a)]
  have eq : chance D i (fun v => v = a) = D.atom i a := by simp [chance]
  rw [eq]

end TotalColoring.FlowChoice
