import TotalColoring.ScreenOutcome
import TotalColoring.SelectionLocalPaths
import TotalColoring.SelectionLocalScoreBudget

/-!
# Inspection sets for the two screening rules

A shared physical vertex or reversed jump is symmetric. For terminal
cores, symmetry also uses that a vertex assigned a nonempty core lies
in it. The screening decision reads only the final selections at the
paths in its inspection set.
-/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {S : Finset V} {n R : ℕ} {T τ b : ℝ} {D : System C S n T τ}

theorem encounters_symm (p q : Trial V C n) (h : q ∈ encounters p) : p ∈ encounters q := by
  apply (mem_encounters _ _).mpr
  rcases (mem_encounters _ _).mp h with ⟨eq, x, hp, hq⟩ | ⟨e, he, i, edge⟩
  · exact Or.inl ⟨eq.symm, x, hq, hp⟩
  · obtain ⟨k, _, rfl⟩ := mem_image.mp he
    refine Or.inr ⟨q.2.2.2.2 i, mem_image.mpr ⟨i, mem_univ _, rfl⟩, k, ?_⟩
    rcases edge with h | h
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · exact Or.inr ⟨h.2.symm, h.1.symm⟩

namespace Zones

variable (F : D.Zones b) (W : VacancyData (Trial V C n) (Site V C n) C R)

theorem mem_sameEnd {p q : Trial V C n} :
    q ∈ F.sameEnd p ↔ q.1 = p.1 ∧ q.2.2.1 ∈ F.core p.2.2.1 := by
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

theorem sameEnd_symm (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (p q : Trial V C n) (h : q ∈ F.sameEnd p) : p ∈ F.sameEnd q := by
  obtain ⟨hc, he⟩ := F.mem_sameEnd.mp h
  refine F.mem_sameEnd.mpr ⟨hc.symm, ?_⟩
  rw [F.same _ _ he]
  exact (roots _).resolve_left (fun empty => notMem_empty _ (empty ▸ he))

theorem inspect_symm (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (p q : Trial V C n) (h : q ∈ F.inspect p) : p ∈ F.inspect q := by
  simp only [inspect, mem_insert, mem_union] at h ⊢
  exact h.imp Eq.symm (Or.imp (encounters_symm p q) (F.sameEnd_symm roots p q))

theorem inspect_readers (roots : ∀ y, F.core y = ∅ ∨ y ∈ F.core y)
    (U : Finset (Trial V C n)) (p : Trial V C n) :
    readers U F.inspect p = F.inspect p ∩ U := by
  ext q
  rw [readers, mem_filter, mem_inter, and_comm]
  exact and_congr_left fun _ => ⟨F.inspect_symm roots q p, F.inspect_symm roots p q⟩

theorem final_rule : W.FinalRule (F.kept W) F.inspect := by
  intro q x y agree
  have count : ((F.sameEnd q).erase q).filter (W.schedule.selected R x) =
      ((F.sameEnd q).erase q).filter (W.schedule.selected R y) := by
    refine filter_congr fun p hp => ?_
    exact agree p (mem_insert_of_mem (mem_union_right _ (mem_erase.mp hp).2))
  unfold kept survives Schedule.screened Schedule.collisionFree
  rw [count, agree q (mem_insert_self _ _)]
  refine and_congr_left fun _ => and_congr_right fun _ => forall_congr' fun p =>
    forall_congr' fun hp => forall_congr' fun _ => not_congr ?_
  exact agree p (mem_insert_of_mem (mem_union_left _ hp))

/-- The extra core hypothesis is needed for symmetry only. -/
theorem kept_change (A : Finset (Site V C n)) (real : A ⊆ W.real)
    (p : Trial V C n) (z : Copies (Trial V C n) (PathRecord R)) :
    |Source.change (W.score (F.kept W) A) p z| ≤ ∑ q,
      if W.schedule.either z q ∧
          ∃ t ∈ F.inspect q, Selection.Link W.schedule.adj (W.schedule.either z) (2 * R) t p
        then W.scoreWeight A q else 0 :=
  W.score_change (F.kept W) A F.inspect (F.retained W) real (F.final_rule W) p z

end Zones
end
end TotalColoring.Oriented.System
