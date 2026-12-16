import TotalColoring.FlowOld
import TotalColoring.FlowTrace

/-! Pair cancellation for matching steps and jumps with coefficients in
a commutative additive monoid. This allows counting modulo two. -/

namespace MultiTotal.Shortcut

open TotalColoring.StoppedWalk TotalColoring.Flow Finset

variable {V D : Type} [DecidableEq V] [AddCommMonoid D]

private theorem split_sum {x y : V} {s : List V} (nd : (x :: y :: s).Nodup) (g : V → D) :
    ∑ u ∈ (x :: y :: s).toFinset, g u = (g x + g y) + ∑ u ∈ s.toFinset, g u := by
  obtain ⟨hx, h⟩ := List.nodup_cons.mp nd
  have hy := (List.nodup_cons.mp h).1
  rw [List.toFinset_cons, sum_insert (by simpa only [List.mem_toFinset] using hx),
    List.toFinset_cons, sum_insert (by simpa only [List.mem_toFinset] using hy), add_assoc]

theorem alternating_sum {M B : Matrix V V ℝ} {a b : V} {s : List V}
    (h : Alternates M B a b s) (nd : s.Nodup) (g : V → D)
    (pair : ∀ x y, 0 < M x y → g x + g y = 0) :
    ∑ x ∈ s.toFinset, g x = 0 := by
  induction h with
  | last step =>
    rw [split_sum nd, pair _ _ step]
    simp
  | step step _ _ ih =>
    rw [split_sum nd, pair _ _ step, zero_add]
    exact ih (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2

open private TotalColoring.Flow.Pick.middle TotalColoring.Flow.Pick.split_trace
  from TotalColoring.FlowTrace

private theorem middle_sum {m : ℕ} (j : Jumps V m) (t : List V) (f : V → D)
    (nd : (TotalColoring.Flow.Pick.middle m j ++ t).Nodup)
    (cancel : ∀ i, f (j i).1 + f (j i).2 = 0) :
    ∑ y ∈ (TotalColoring.Flow.Pick.middle m j ++ t).toFinset, f y =
      ∑ y ∈ t.toFinset, f y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [TotalColoring.Flow.Pick.middle, List.cons_append, List.cons_append] at nd ⊢
    rw [split_sum nd, cancel 0, zero_add]
    exact ih _ (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2 (fun i => cancel i.succ)

theorem jump_sum {n : ℕ} {a : Pick V n} {x : V}
    (nd : (x :: Pick.tail a).Nodup) (f : V → D)
    (cancel : ∀ u v, Pick.jump x a u v → f u + f v = 0) :
    ∑ y ∈ (x :: Pick.tail a).toFinset, f y = if a.2.isSome then f a.1 else 0 := by
  obtain ⟨m,j,t,eq,edge,ht⟩ := TotalColoring.Flow.Pick.split_trace x a
  rw [eq] at nd ⊢
  rw [middle_sum j t f nd (fun i => cancel _ _ ((edge _ _).mpr ⟨i,.inl ⟨rfl,rfl⟩⟩)),ht]
  split <;> simp

end MultiTotal.Shortcut
