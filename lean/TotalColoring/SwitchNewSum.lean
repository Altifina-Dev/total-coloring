import TotalColoring.SwitchMisses

/-! The free vertices after switching contribute just the endpoint
sum along a selected route. Actual jumps occupy both incident vertices.
A shortcut leaves both free, with opposite contributions. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical

variable {V C : Type} [DecidableEq V]

private theorem sum_between {m : ℕ} (g : V → ℝ) (a b : V) (j : Jumps V m)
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

variable [Fintype V] {G : SimpleGraph V} {S : Finset V} {n : ℕ} {T τ : ℝ}
    {D : System C S n T τ} {H : Transfers V C} {A : Classes G C}
    {K : Trial V C n → Prop} (F : D.Pack H K) (R : D.Realization H A)
    {q : Trial V C n}

private theorem Pack.free_without_jump (hq : K q) {x : V} (hx : x ∈ visits q)
    (avoid : ∀ y, Jump q x y → ¬G.Adj x y) : (F.switched R).free q.1 x := by
  rintro y (⟨_, off, _⟩ | ⟨adj, p, hp, hc, jump⟩)
  · exact off ⟨q, hq, rfl, hx⟩
  · have eq := F.same hp hq hc jump.visited hx
    subst p
    exact avoid y jump adj

theorem Pack.new_sum (f : V → ℝ)
    (shortcut : ∀ c x y, 0 < damped (D.R c) (D.K c) D.σ D.t x y →
      ¬G.Adj x y → f x + f y = 0) (hq : K q) :
    (∑ x ∈ visits q, if (F.switched R).free q.1 x then f x else 0) =
      f q.2.1 + f q.2.2.1 := by
  have pos := (F.allowed q hq).2
  let g (x : V) := if (F.switched R).free q.1 x then f x else 0
  have endpoint (x : V) (hx : x ∈ visits q) (e : x = q.2.1 ∨ x = q.2.2.1) : g x = f x := by
    refine ite_eq_left (F.free_without_jump R hq hx ?_)
    intro y jump
    exact (not_or.mpr ((D.jump_iff pos x).mp ⟨y, jump⟩).2 e).elim
  have free {x y : V} (jump : Jump q x y) (miss : ¬G.Adj x y) : g x = f x := by
    refine ite_eq_left (F.free_without_jump R hq jump.visited ?_)
    intro z other adj
    exact miss ((D.jump_unique pos other jump) ▸ adj)
  have cancel (i : Fin (q.2.2.2.1.val + 2)) :
      g (q.2.2.2.2 i).1 + g (q.2.2.2.2 i).2 = 0 := by
    let x := (q.2.2.2.2 i).1
    let y := (q.2.2.2.2 i).2
    have jump : Jump q x y := ⟨i, .inl ⟨rfl, rfl⟩⟩
    change g x + g y = 0
    by_cases adj : G.Adj x y
    · have edge : (F.switched R).edge q.1 x y := .inr ⟨adj, q, hq, rfl, jump⟩
      have left : ¬(F.switched R).free q.1 x := fun h => h y edge
      have right : ¬(F.switched R).free q.1 y := fun h => h x ((F.switched R).symm edge)
      simp [g, left, right]
    · rw [free jump adj, free jump.symm (fun h => adj h.symm)]
      exact shortcut q.1 x y (D.jump_positive pos i) adj
  obtain ⟨first, last⟩ := D.ends_visit pos
  exact (sum_between g _ _ _ (D.valid q pos).2.2 cancel).trans
    (congrArg₂ (· + ·) (endpoint _ first (.inl rfl)) (endpoint _ last (.inr rfl)))

end TotalColoring.Oriented.System
