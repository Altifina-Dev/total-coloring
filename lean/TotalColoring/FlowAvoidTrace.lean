import TotalColoring.FlowProtect

/-! Two tests for the same transfer obstruction. The first is symmetric.
The second only marks entry into a visited set, so that a matching
edge with both ends visited contributes nothing to the row bound. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

namespace Transfers

variable {V C : Type} (H : Transfers V C) (c : C)

def insertedAt (x y : V) : Prop := ∃ e ∈ H.inserted, sameEdge e.1 e.2 x y

theorem inserted_symm (x y : V) : H.insertedAt x y ↔ H.insertedAt y x := by
  unfold insertedAt sameEdge
  exact exists_congr fun _ => and_congr_right fun _ => by tauto

def touch (x y : V) := x ∈ H.used c ∨ y ∈ H.used c

def enter (x y : V) := x ∉ H.used c ∧ y ∈ H.used c

def blocked (x y : V) := H.enter c x y ∨ H.insertedAt x y

private theorem trace (n : ℕ) (x y : V) (j : Jumps V n) :
    hits (H.touch c) H.insertedAt n x y j ↔
      (∃ u ∈ vertices n x y j, u ∈ H.used c) ∨ ∃ i, H.insertedAt (j i).1 (j i).2 := by
  induction n generalizing x with
  | zero => simp [hits, touch, vertices]
  | succ n ih =>
    rw [hits, ih]
    simp only [vertices, List.mem_cons, or_and_right, exists_or, exists_eq_left,
      Fin.exists_fin_succ, Fin.tail, touch]
    simp only [or_assoc, or_left_comm, or_comm]

theorem badRoute_iff [DecidableEq V] {n : ℕ} (x y : V) (r : Route V n) :
    H.badRoute (c, x, y, r) ↔ hits (H.touch c) H.insertedAt (r.1.val + 2) x y r.2 := by
  rw [H.trace c]
  simp only [badRoute, visits, not_disjoint_iff, List.mem_toFinset, insertedAt]
  exact or_congr_right ⟨fun ⟨e, he, i, hit⟩ => ⟨i, e, he, hit⟩,
    fun ⟨i, e, he, hit⟩ => ⟨e, he, i, hit⟩⟩

theorem first_entry (n : ℕ) (x y : V) (j : Jumps V n) (hx : x ∉ H.used c) :
    hits (H.touch c) H.insertedAt n x y j ↔ hits (H.enter c) (H.blocked c) n x y j := by
  induction n generalizing x with
  | zero => simp [hits, touch, enter, hx]
  | succ n ih =>
    rw [hits, hits]
    by_cases hz : (j 0).1 ∈ H.used c
    · simp [touch, enter, hx, hz]
    by_cases hw : (j 0).2 ∈ H.used c
    · have tail : hits (H.touch c) H.insertedAt n (j 0).2 y (Fin.tail j) := by
        cases n <;> simp [hits, touch, hw]
      simp [blocked, enter, hz, hw, tail]
    simp only [ih _ _ hw, touch, blocked, enter, hx, hz, hw, not_false_eq_true,
      and_false, false_or]

theorem inserted_degree [Fintype V] [Fintype C] {a : ℝ}
    (sites : ∀ x, ((univ.filter fun k => x ∈ H.used k).card : ℝ) ≤ a)
    (per : ∀ x, ∃ E : C → Finset V, (∀ k, (E k).card ≤ 2) ∧
      ∀ y, H.insertedAt x y → ∃ k, x ∈ H.used k ∧ y ∈ E k) (x : V) :
    ((univ.filter (H.insertedAt x)).card : ℝ) ≤ 2*a := by
  obtain ⟨E, small, cover⟩ := per x
  let T := univ.filter fun k => x ∈ H.used k
  have sub : univ.filter (H.insertedAt x) ⊆ T.biUnion E := by
    intro y hy
    obtain ⟨k, hk, hit⟩ := cover y (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩, hit⟩
  have b : (univ.filter (H.insertedAt x)).card ≤ T.card * 2 := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    simpa using sum_le_sum (s := T) (fun k _ => small k)
  have br : ((univ.filter (H.insertedAt x)).card : ℝ) ≤ T.card * 2 := by exact_mod_cast b
  have t : (T.card : ℝ) ≤ a := sites x
  linarith only [br, t]

end Transfers

end
end TotalColoring.Oriented.System
