import TotalColoring.FlowFree
import TotalColoring.FlowCoreTerminals
import TotalColoring.SwitchDiscrepancy

/-! Section 7. A real jump covers both its ends. The signs cancel
across a shortcut, where both ends remain free. The discrepancy changes
by the sign of an ordinary endpoint or its negative for a direct step. -/

namespace TotalColoring.Flow.Batch

open Oriented.System Finset
open scoped Classical

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C]
    {S : C → Finset V} {n : ℕ} {G F : SimpleGraph V} {live : Finset V}
    {B : Classes F C} {x : Index S → Pick V n}
    (H : Batch G live B x) (U W : Finset V)
    (old : ∀ i, (∑ v ∈ (track x i).toFinset, if B.free i.1 v then sign U W v else 0) =
      if (x i).2.isSome then 0 else sign U W (x i).1)
    (shortcut : ∀ i u v, moves x i u v → ¬G.Adj u v → sign U W u + sign U W v = 0)

include H

theorem free_jump {i : Index S} {u v : V} (step : moves x i u v) :
    H.switched.free i.1 u ↔ ¬G.Adj u v := by
  have seen : u ∈ track x i := Pick.jump_mem step
  rw [H.free_on seen]
  refine ⟨fun h => h v step, fun no w next => ?_⟩
  rwa [Pick.jump_unique (H.simple i) next step]

include shortcut

theorem new_sum (i : Index S) :
    (∑ v ∈ (track x i).toFinset, if H.switched.free i.1 v then sign U W v else 0) =
      if (x i).2.isSome then sign U W (x i).1 else 0 := by
  let f (v : V) := if H.switched.free i.1 v then sign U W v else 0
  have cancel (u v) (step : moves x i u v) : f u + f v = 0 := by
    have rev : moves x i v u := Pick.jump_flip step
    by_cases edge : G.Adj u v
    · simp [f, H.free_jump step, H.free_jump rev, edge, edge.symm]
    rw [show f u = sign U W u from ite_eq_left ((H.free_jump step).mpr edge),
      show f v = sign U W v from ite_eq_left ((H.free_jump rev).mpr (mt SimpleGraph.Adj.symm edge))]
    exact shortcut i u v step edge
  refine (Pick.jump_sum (H.simple i) f cancel).trans ?_
  by_cases long : (x i).2.isSome
  · simp [long, f, H.end_free i long]
  simp [long]

include old

theorem signed_change (c : C) :
    H.switched.discrepancy U W c - B.discrepancy U W c =
      ∑ i ∈ terminals x (U ∪ W) c, if (x i).2.isSome then sign U W (x i).1
        else -sign U W (x i).1 := by
  let A := univ.filter fun i : Index S => i.1 = c
  let T (i : Index S) := (track x i).toFinset
  let f (v : V) := (if H.switched.free c v then sign U W v else 0) -
    (if B.free c v then sign U W v else 0)
  let g (i : Index S) := if (x i).2.isSome then sign U W (x i).1 else -sign U W (x i).1
  have dis : (A : Set (Index S)).PairwiseDisjoint T := by
    intro i hi j hj ne
    have col : i.1 = j.1 := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    exact disjoint_left.mpr fun _ left right => ne
      (H.same col (List.mem_toFinset.mp left) (List.mem_toFinset.mp right))
  rw [Classes.signed, Classes.signed, ← sum_sub_distrib]
  calc
    _ = ∑ v ∈ A.biUnion T, f v := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro v _ out
      have unseen : v ∉ used x c := by
        intro hv
        obtain ⟨i, col, seen⟩ := (mem_used x c v).mp hv
        exact out (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, col⟩, List.mem_toFinset.mpr seen⟩)
      simp only [f, H.free_off unseen, sub_self]
    _ = ∑ i ∈ A, ∑ v ∈ T i, f v := sum_biUnion dis
    _ = ∑ i ∈ A, g i := by
      refine sum_congr rfl fun i hi => ?_
      have col : i.1 = c := (mem_filter.mp hi).2
      have before := old i
      have after := H.new_sum U W shortcut i
      rw [col] at before after
      unfold f T
      rw [sum_sub_distrib, after, before]
      by_cases long : (x i).2.isSome <;> simp [g, long]
    _ = _ := by
      have sub : terminals x (U ∪ W) c ⊆ A := fun i hi =>
        mem_filter.mpr ⟨mem_univ _, ((mem_terminals _ _ _ i).mp hi).1⟩
      symm
      refine sum_subset sub ?_
      intro i hi out
      have miss : (x i).1 ∉ U ∪ W := fun hit => out
        ((mem_terminals _ _ _ i).mpr ⟨(mem_filter.mp hi).2, hit⟩)
      simp [sign_outside U W _ miss]

theorem discrepancy_one (c : C) :
    |H.switched.discrepancy U W c - B.discrepancy U W c| ≤
      ((terminals x (U ∪ W) c).card : ℝ) := by
  rw [H.signed_change U W old shortcut c]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _i ∈ terminals x (U ∪ W) c, (1 : ℝ)) ?_ (by simp)
  refine sum_le_sum fun i _ => ?_
  split
  · exact sign_small U W _
  rw [abs_neg]
  exact sign_small U W _

theorem discrepancy_total :
    (∑ c, |H.switched.discrepancy U W c - B.discrepancy U W c|) ≤
      ∑ c, ((terminals x (U ∪ W) c).card : ℝ) :=
  sum_le_sum fun c _ => H.discrepancy_one U W old shortcut c

end TotalColoring.Flow.Batch
