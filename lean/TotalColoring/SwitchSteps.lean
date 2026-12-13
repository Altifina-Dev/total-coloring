import TotalColoring.Encounter
import TotalColoring.RouteEnds

/-! Recover the matching steps and the indexed jumps of a positive route
from its alternating list of physical vertices. -/

namespace TotalColoring.Oriented.System

open StoppedWalk

variable {V C : Type} {M A : Matrix V V ℝ} {a b x u v : V} {s : List V}

private theorem paired_in_list (h : Alternates M A a b s) (hx : x ∈ s) :
    ∃ y ∈ s, 0 < M x y ∨ 0 < M y x := by
  induction h with
  | @last a b hm =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, by simp, .inl hm⟩
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨a, by simp, .inr hm⟩
  | @step a z w b s hm _ _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨z, by simp, .inl hm⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, by simp, .inr hm⟩
    obtain ⟨y, hy, hit⟩ := ih hx
    exact ⟨y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy), hit⟩

private theorem next_jump (h : Alternates M A a b (a :: u :: s)) (head : s.head? = some v) :
    0 < A u v ∧ Alternates M A v b s := by
  cases h with
  | last => contradiction
  | @step _ _ w _ _ _ hj rest =>
    have eq : s.head? = some w := by cases rest <;> rfl
    obtain rfl := Option.some.inj (eq.symm.trans head)
    exact ⟨hj, rest⟩

private theorem indexed_jump {k : ℕ} {j : Jumps V k} (h : Alternates M A a b (vertices k a b j))
    (i : Fin k) : 0 < A (j i).1 (j i).2 := by
  induction k generalizing a with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have head : (vertices k (j 0).2 b (Fin.tail j)).head? = some (j 0).2 := by
      cases k <;> rfl
    rw [vertices] at h
    obtain ⟨hj, rest⟩ := next_jump h head
    cases i using Fin.cases with
    | zero => exact hj
    | succ i => exact ih rest i

variable [Fintype V] [DecidableEq V] {S : Finset V} {n : ℕ} {T τ : ℝ}
    (D : System C S n T τ) {q : Trial V C n}

theorem paired_visit (hp : 0 < full S D.weights q) {x : V} (hx : x ∈ visits q) :
    ∃ y ∈ visits q, 0 < D.M q.1 x y ∨ 0 < D.M q.1 y x := by
  obtain ⟨y, hy, hit⟩ := paired_in_list (D.valid q hp).2.1 (List.mem_toFinset.mp hx)
  exact ⟨y, List.mem_toFinset.mpr hy, hit⟩

theorem jump_positive (hp : 0 < full S D.weights q) (i : Fin (q.2.2.2.1.val + 2)) :
    0 < damped (D.R q.1) (D.K q.1) D.σ D.t (q.2.2.2.2 i).1 (q.2.2.2.2 i).2 :=
  indexed_jump (D.valid q hp).2.1 i

theorem ends_visit (hp : 0 < full S D.weights q) :
    q.2.1 ∈ visits q ∧ q.2.2.1 ∈ visits q := by
  refine ⟨List.mem_toFinset.mpr ?_, List.mem_toFinset.mpr (last_mem (D.valid q hp).2.1)⟩
  rw [vertices]
  exact List.mem_cons_self

end TotalColoring.Oriented.System
