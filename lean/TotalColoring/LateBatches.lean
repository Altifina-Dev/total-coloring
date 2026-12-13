import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Vertices in the same batch have disjoint closed neighbourhoods.
The square graph has fewer than (k + 1)² neighbours at each vertex,
so a greedy colouring suffices. -/

namespace TotalColoring.LateChoice

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem greedy (G : SimpleGraph X) [DecidableRel G.Adj] {m : ℕ} (hm : 0 < m)
    (bound : ∀ x, G.degree x < m) : ∃ f : X → Fin m, ∀ x y, G.Adj x y → f x ≠ f y := by
  have build (T : Finset X) :
      ∃ f : X → Fin m, ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → f x ≠ f y := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, hm⟩, by simp⟩
    | @insert a T _ ih =>
      obtain ⟨f, proper⟩ := ih
      have few : ((G.neighborFinset a).image f).card < (univ : Finset (Fin m)).card := by
        rw [card_univ, Fintype.card_fin]
        exact card_image_le.trans_lt (by rw [card_neighborFinset_eq_degree]; exact bound a)
      obtain ⟨c, _, fresh⟩ := exists_mem_notMem_of_card_lt_card few
      have avoids (y) (adj : G.Adj a y) : c ≠ f y := fun eq =>
        fresh (mem_image.mpr ⟨y, (G.mem_neighborFinset a y).mpr adj, eq.symm⟩)
      refine ⟨Function.update f a c, ?_⟩
      intro x hx y hy adj
      by_cases ex : x = a
      · subst x
        simpa [Function.update_of_ne adj.ne.symm] using avoids y adj
      by_cases ey : y = a
      · subst y
        simpa [Function.update_of_ne ex] using (avoids x adj.symm).symm
      rw [Function.update_of_ne ex, Function.update_of_ne ey]
      exact proper x ((mem_insert.mp hx).resolve_left ex) y ((mem_insert.mp hy).resolve_left ey) adj
  obtain ⟨f, ok⟩ := build univ
  exact ⟨f, fun x y => ok x (mem_univ _) y (mem_univ _)⟩

variable (J : SimpleGraph X) [DecidableRel J.Adj] {k : ℕ}

private def square : SimpleGraph X where
  Adj x y := x ≠ y ∧ ¬Disjoint (insert x (J.neighborFinset x)) (insert y (J.neighborFinset y))
  symm.symm _ _ h := ⟨h.1.symm, fun dis => h.2 dis.symm⟩
  loopless.irrefl _ h := h.1 rfl

private theorem square_degree (bound : ∀ x, J.degree x ≤ k) (x : X) :
    (square J).degree x < (k + 1) ^ 2 := by
  let N (v : X) := insert v (J.neighborFinset v)
  have size (v : X) : (N v).card ≤ k + 1 := by
    unfold N
    rw [card_insert_of_notMem (J.notMem_neighborFinset_self v), card_neighborFinset_eq_degree]
    exact Nat.add_le_add_right (bound v) 1
  have sub : insert x ((square J).neighborFinset x) ⊆ (N x).biUnion N := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_biUnion.mpr ⟨_, mem_insert_self _ _, mem_insert_self _ _⟩
    have adj := ((square J).mem_neighborFinset x y).mp hy
    obtain ⟨z, hx, hz⟩ := not_disjoint_iff.mp adj.2
    refine mem_biUnion.mpr ⟨z, hx, ?_⟩
    rcases mem_insert.mp hz with rfl | hit
    · exact mem_insert_self _ _
    exact mem_insert_of_mem ((J.mem_neighborFinset z y).mpr ((J.mem_neighborFinset y z).mp hit).symm)
  have cap := (card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum (s := N x) (fun v _ => size v)))
  rw [card_insert_of_notMem ((square J).notMem_neighborFinset_self x),
    card_neighborFinset_eq_degree, sum_const, smul_eq_mul] at cap
  rw [sq]
  exact cap.trans (Nat.mul_le_mul_right _ (size x))

theorem batches (bound : ∀ x, J.degree x ≤ k) :
    ∃ f : X → Fin ((k + 1) ^ 2), ∀ x y, x ≠ y → f x = f y →
      Disjoint (insert x (J.neighborFinset x)) (insert y (J.neighborFinset y)) := by
  obtain ⟨f, ok⟩ := greedy (square J) (pow_pos (Nat.succ_pos k) 2) (square_degree J bound)
  refine ⟨f, fun x y ne eq => ?_⟩
  by_contra hit
  exact ok x y ⟨ne, hit⟩ eq

end
end TotalColoring.LateChoice
