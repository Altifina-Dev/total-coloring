import TotalColoring.FlowWatchUsed
import TotalColoring.FlowLoadsTable
import TotalColoring.FlowConflictUsage

/-! The expected hit count is bounded by the starts in the test
plus its total noninitial visit load. -/

namespace TotalColoring.Flow.Table

open Finset FlowChoice
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] {S : C → Finset V}
    {n : ℕ} (T : Table S n) {p : ℝ}

private theorem first_mass (F : C → V → Prop) :
    T.hitMass (fun i _ => F i.1 i.2.val) =
      ∑ c, ∑ x ∈ S c, if F c x then (1:ℝ) else 0 := by
  rw [hitMass, Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_attach (S c) (fun x => if F c x then (1:ℝ) else 0)]
  refine sum_congr rfl fun x _ => ?_
  by_cases hit : F c x.val <;> simp [chance, hit, T.law.total]

variable [DecidableEq V]

theorem point_mass (visits : ∀ c v, T.visitLoad c v ≤ p)
    (U : Finset (Finset V)) (v : V) :
    T.hitMass (visitTest U (.inr v)) ≤ startCount S v + Fintype.card C * p := by
  let F (i : Index S) (_ : Pick V n) := v = i.2.val
  let H (_ : Index S) (a : Pick V n) := v ∈ Pick.tail a
  have eq : visitTest U (.inr v) = (fun i a => F i a ∨ H i a) := by
    funext i a
    exact propext List.mem_cons
  rw [eq]
  refine (T.hitMass_or F H).trans (add_le_add ?_ ?_)
  · unfold F startCount
    rw [T.first_mass (fun _ x => v = x)]
    calc
      _ = ∑ c, ∑ x ∈ S c, if v = x then (1:ℝ) else 0 := by
        refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_
        by_cases eq : v = x <;> simp [eq]
      _ ≤ _ := by simp
  · rw [← card_univ]
    exact T.hitMass_cover H univ (fun c i a => c = i.1 ∧ v ∈ Pick.tail a)
      (fun i _ _ mem => ⟨i.1, mem_univ _, rfl, mem⟩) (fun c _ => T.visit_mass visits c v)

theorem set_mass (visits : ∀ c v, T.visitLoad c v ≤ p)
    (U : Finset (Finset V)) (c : C) (Y : Finset V) (hy : Y ∈ U) :
    T.hitMass (visitTest U (.inl (c,Y))) ≤ ((S c ∩ Y).card : ℝ) + Y.card * p := by
  let F (i : Index S) (_ : Pick V n) := c = i.1 ∧ i.2.val ∈ Y
  let H (i : Index S) (a : Pick V n) := c = i.1 ∧ ∃ v ∈ Y, v ∈ Pick.tail a
  have eq : visitTest U (.inl (c,Y)) = (fun i a => F i a ∨ H i a) := by
    funext i a
    apply propext
    constructor
    · rintro ⟨_, same, v, hv, mem⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · exact .inl ⟨same, hv⟩
      exact .inr ⟨same, v, hv, tail⟩
    · rintro (⟨same, mem⟩|⟨same, v, hv, mem⟩)
      · exact ⟨hy, same, _, mem, List.mem_cons_self⟩
      exact ⟨hy, same, v, hv, List.mem_cons.mpr (.inr mem)⟩
  rw [eq]
  refine (T.hitMass_or F H).trans (add_le_add ?_ ?_)
  · unfold F
    rw [T.first_mass (fun e x => c = e ∧ x ∈ Y), sum_eq_single c]
    · simp
    · intro e _ ne
      simp [ne.symm]
    · simp
  · refine T.hitMass_cover H Y (fun v i a => c = i.1 ∧ v ∈ Pick.tail a) ?_
      (fun v _ => T.visit_mass visits c v)
    rintro i a _ ⟨same, v, hv, tail⟩
    exact ⟨v, hv, same, tail⟩

end TotalColoring.Flow.Table
