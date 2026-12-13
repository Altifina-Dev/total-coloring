import TotalColoring.BalanceParallel
import TotalColoring.BalanceSlice

/-! Extend simultaneous changes on a subpalette to the whole
coloring. This leaves all other sets of misses unchanged. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C D I : Type} {G : SimpleGraph V} (A : Classes G C)
    (e : D ↪ C) {fine coarse : Finset (Finset V)} {flip : V → Prop}
    {pair : D ≃ I × Bool} (H : Doubles (slice A e) fine coarse flip pair)
    (f : H.Signal → Bool)

def turn := liftChange A e (action pair (H.choice f)) (H.compatible f)

theorem turn_covers (full : A.covers) : (turn A e H f).covers :=
  recolor_covers A _ (extend_consistent A e _ (H.compatible f)) full

theorem turn_used (a : D) : used (turn A e H f) (e a) = used (H.altered f) a :=
  lift_inside A e _ (H.compatible f) a

theorem turn_free (a : D) (x : V) : (turn A e H f).free (e a) x ↔ (H.altered f).free a x := by
  rw [free_iff_not_used, free_iff_not_used, turn_used]

theorem turn_fixed (a : C) (ha : a ∉ Set.range e) :
    (turn A e H f).free a = A.free a := by
  funext x
  rw [propext (free_iff_not_used _ _ _), propext (free_iff_not_used A _ _)]
  rw [show used (turn A e H f) a = used A a from lift_outside A e _ (H.compatible f) a ha]

theorem turn_smooth (grp : Grouping fine coarse flip) (good : Smooth A fine coarse flip) :
    Smooth (turn A e H f) fine coarse flip := by
  constructor
  · intro S hs
    apply preserve_gap (good.1 S hs)
    intro c
    by_cases hc : c ∈ Set.range e
    · obtain ⟨a,rfl⟩ := hc
      obtain ⟨u,v,both⟩ := H.count_interval f grp hs a
      refine ⟨e u, e v, ?_⟩
      simp only [count, turn_used]
      exact both
    · have eq : count (turn A e H f) S c = count A S c :=
        congrArg (fun p => (S.filter p).card) (lift_outside A e _ (H.compatible f) c hc)
      exact ⟨c,c,by simp [eq]⟩
  · intro S hs
    apply preserve_gap (good.2 S hs)
    intro c
    by_cases hc : c ∈ Set.range e
    · obtain ⟨a,rfl⟩ := hc
      obtain ⟨u,v,both⟩ := H.score_interval f grp hs a
      refine ⟨e u, e v, ?_⟩
      simp only [score, turn_used]
      exact both
    · have eq : score (turn A e H f) flip S c = score A flip S c :=
        congrArg (fun p => (S.filter (signed flip p)).card) (lift_outside A e _ (H.compatible f) c hc)
      exact ⟨c,c,by simp [eq]⟩

end
end TotalColoring.Kempe
