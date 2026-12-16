import MultiMain.StageNames
import MultiTotal.Simple

/-!
## Original incidences after a stage

Every surviving original name has a unique copy index and a specific
name in the graph before the exchange. Its other endpoint lies in the
same copy. The fresh virtual edges and vertical edges have no such name.
-/

namespace MultiTotal.Stage

open Finset TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E F : Type} [Fintype V] [Fintype F] [DecidableEq E]
    {G : Graph V E} {C K D : Finset E} {X : Graph V F} {q : V → ℕ}
    {d : ℕ} [NeZero d] {i : Copies d} {x : V} {e : SuccessorEdge C K F q d}

theorem original_at (he : e ∈ (successor G C K X q d).star (originals C K D F q d) (i,x)) :
    ∃ w : ↥(C \ K), e = .inl (i, .inl w) ∧ w.val ∈ G.star D x ∧
      (successor G C K X q d).other (i,x) e = (i, G.other x w.val) := by
  obtain ⟨hit, inc⟩ := (successor G C K X q d).mem_star.mp he
  rcases e with ⟨j, w | f⟩ | b
  · have old : w.val ∈ D := (mem_filter.mp hit).2
    change (j,G.a w.val) = (i,x) ∨ (j,G.b w.val) = (i,x) at inc
    simp only [Prod.mk.injEq] at inc
    have eq : j = i := inc.elim And.left And.left
    subst i
    refine ⟨w, rfl, G.mem_star.mpr ⟨old, inc.imp And.right And.right⟩, ?_⟩
    have left : (successor G C K X q d).a (.inl (j, .inl w)) = (j,G.a w.val) := rfl
    have right : (successor G C K X q d).b (.inl (j, .inl w)) = (j,G.b w.val) := rfl
    unfold Graph.other
    rw [left, right]
    by_cases h : G.a w.val = x <;> simp [h]
  · exact False.elim (mem_filter.mp hit).2
  · exact False.elim (mem_filter.mp hit).2

end
end MultiTotal.Stage
