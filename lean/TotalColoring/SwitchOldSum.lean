import TotalColoring.SwitchVisit

/-! Before the switch, each actual matching step has two occupied ends.
A shortcut has two free ends whose contributions cancel. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

variable {V C : Type} [DecidableEq V]

private theorem split_pair {x y : V} {s : List V} (nd : (x :: y :: s).Nodup) (g : V → ℝ) :
    ∑ u ∈ (x :: y :: s).toFinset, g u = (g x + g y) + ∑ u ∈ s.toFinset, g u := by
  obtain ⟨hx, h⟩ := List.nodup_cons.mp nd
  have hy := (List.nodup_cons.mp h).1
  rw [List.toFinset_cons, sum_insert (by simpa only [List.mem_toFinset] using hx),
    List.toFinset_cons, sum_insert (by simpa only [List.mem_toFinset] using hy), add_assoc]

private theorem paired_sum {M B : Matrix V V ℝ} {a b : V} {s : List V}
    (h : Alternates M B a b s) (nd : s.Nodup) (g : V → ℝ)
    (pair : ∀ x ∈ s, ∀ y ∈ s, 0 < M x y → g x + g y = 0) :
    ∑ x ∈ s.toFinset, g x = 0 := by
  induction h with
  | @last x y hm =>
    rw [split_pair nd, pair x (by simp) y (by simp) hm]
    simp
  | @step x y w z t hm _ _ ih =>
    rw [split_pair nd, pair x (by simp) y (by simp) hm, zero_add]
    apply ih (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    intro u hu v hv
    exact pair u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)) v
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))

variable [Fintype V] {G : SimpleGraph V} {S : Finset V} {n : ℕ} {T τ : ℝ}
    {D : System C S n T τ} {H : Transfers V C} {A : Classes G C}
    {K : Trial V C n → Prop} (F : D.Pack H K) (R : D.Realization H A)

include F R in
theorem Pack.old_sum (f : V → ℝ)
    (shortcut : ∀ c x y, 0 < D.M c x y → ¬ A.edge c x y →
      x ∉ H.used c → y ∉ H.used c → f x + f y = 0)
    {q : Trial V C n} (hq : K q) :
    (∑ x ∈ visits q, if A.free q.1 x then f x else 0) = 0 := by
  have valid := D.valid q (F.allowed q hq).2
  refine paired_sum valid.2.1 valid.2.2 (fun x => if A.free q.1 x then f x else 0) ?_
  intro x hx y hy hm
  have ux := F.untouched hq (List.mem_toFinset.mpr hx)
  have uy := F.untouched hq (List.mem_toFinset.mpr hy)
  rcases R.matching q.1 x y ux uy hm with edge | ⟨_, _, fx, fy⟩
  · have nx : ¬A.free q.1 x := fun free => free y edge
    have ny : ¬A.free q.1 y := fun free => free x (A.symm edge)
    simp only [ite_eq_right nx, ite_eq_right ny, zero_add]
  · rw [ite_eq_left fx, ite_eq_left fy]
    exact shortcut q.1 x y hm (fx y) ux uy

end
end TotalColoring.Oriented.System
