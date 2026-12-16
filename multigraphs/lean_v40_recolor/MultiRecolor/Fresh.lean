import MultiRecolor.New
import MultiTransfer.Partners

/-! A selected path contributes its terminal sign. Each actual
jump covers both endpoints, and each jump with no name has
opposite endpoint signs. The path sum follows SwitchNewSum in v66. -/

namespace MultiTotal.Walk

open Finset TotalColoring.StoppedWalk TotalColoring.Oriented TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V C : Type} [DecidableEq V]

private theorem pack_between {m : ℕ} (g : V → ℝ) (a b : V) (j : Jumps V m)
    (nd : (vertices m a b j).Nodup) (cancel : ∀ i, g (j i).1 + g (j i).2 = 0) :
    ∑ x ∈ (vertices m a b j).toFinset, g x = g a + g b := by
  induction m generalizing a with
  | zero =>
    rw [vertices, List.nodup_cons, List.mem_singleton] at nd
    simp [vertices, nd.1]
  | succ m ih =>
    rw [vertices, List.nodup_cons, List.nodup_cons] at nd
    rw [vertices, List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp nd.1),
      List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp nd.2.1),
      ih (j 0).2 (Fin.tail j) nd.2.2 (fun i => cancel i.succ),
      ← add_assoc (g (j 0).1), cancel 0, zero_add]

variable {E I : Type} [Fintype V] [Fintype I] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m : ℕ} {u z γ d T τ : ℝ} {X : System C S m T τ}
    {H : System.Transfers V C} {K : Trial V C m → Prop}

local notation "L" => short A B (remain (actual G R u))

set_option maxHeartbeats 1500000 in
theorem PathEstimates.pack_new_sum (spec : PathEstimates G U R F A B S u z γ d X)
    (pack : X.Pack H K) (zones : Walk.Zones A B S) (k : I) (q : Trial V C m) (hq : K q) :
    (∑ x ∈ visits q, if ¬(G.star (packEdges G R F u (L) K q.1) x).Nonempty then
      sign (A k) (B k) x else 0) = sign (A k) (B k) q.2.1 + sign (A k) (B k) q.2.2.1 := by
  have pos := (pack.allowed q hq).2
  let f := sign (A k) (B k)
  let Y := packEdges G R F u (L) K q.1
  let g (x : V) := if ¬(G.star Y x).Nonempty then f x else 0
  have endpoint (x : V) (hx : x ∈ visits q) (e : x = q.2.1 ∨ x = q.2.2.1) : g x = f x := by
    refine ite_eq_left ?_
    intro hit
    obtain ⟨y,jump,_⟩ := (packEdges_hit G R F u (L) pack hq hx).mp hit
    exact (not_or.mpr ((X.jump_iff pos x).mp ⟨y,jump⟩).2 e).elim
  have cancel (i : Fin (q.2.2.2.1.val + 2)) :
      g (q.2.2.2.2 i).1 + g (q.2.2.2.2 i).2 = 0 := by
    let x := (q.2.2.2.2 i).1
    let y := (q.2.2.2.2 i).2
    have jump : Jump q x y := ⟨i,.inl ⟨rfl,rfl⟩⟩
    change g x + g y = 0
    have lx : (G.star Y x).Nonempty ↔ pick G R F u (L) x y ≠ none :=
      packEdges_jump G R F u (L) pack hq jump
    have ly : (G.star Y y).Nonempty ↔ pick G R F u (L) x y ≠ none := by
      rw [pick_symm G R F u (L) x y]
      exact packEdges_jump G R F u (L) pack hq jump.symm
    by_cases h : pick G R F u (L) x y = none
    · have cross := spec.names.jump_name q.1 x y (X.jump_positive pos i)
      rw [(spec.names.2.2 q.1).2.2.1,h] at cross
      obtain ⟨j,hj⟩ := cross
      simp only [g,lx,ly,h,ne_eq,not_true_eq_false,not_false_eq_true,ite_true]
      exact zones.sign_cancel hj k
    unfold g
    rw [ite_eq_right (not_not.mpr (lx.mpr h)), ite_eq_right (not_not.mpr (ly.mpr h)), add_zero]
  obtain ⟨first,last⟩ := X.ends_visit pos
  exact (pack_between g _ _ _ (X.valid q pos).2.2 cancel).trans
    (congrArg₂ (· + ·) (endpoint _ first (.inl rfl)) (endpoint _ last (.inr rfl)))

end
end MultiTotal.Walk
