import TotalColoring.RestoreHelpers
import TotalColoring.RestorePair
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Pair the units of demand in a block. On either side, exclude
sites with positive demand and neighbors of the opposite request.
The remaining edges supply distinct helpers on each side. -/

namespace TotalColoring.Restore

open Finset

theorem choose_block {V : Type} [DecidableEq V] [Fintype V] (L Z : Finset V) (q : V → ℕ)
    (E : Finset (V × V)) (F : SimpleGraph V) [DecidableRel F.Adj] {d : ℕ}
    (left : ∀ x, (E.filter fun e => e.1 = x).card ≤ d)
    (right : ∀ y, (E.filter fun e => e.2 = y).card ≤ d)
    (loc : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ Z) (low : ∀ x, F.degree x ≤ 2 * d)
    (big : (2 * (∑ v ∈ L, q v) + 2 * (∑ v ∈ Z, q v) + 4 * d) * d < E.card) :
    ∃ (I : Type) (_ : Fintype I) (x y u v : I → V),
      (∀ i, x i ∈ L ∧ y i ∈ Z ∧ (u i, v i) ∈ E ∧ 0 < q (x i) ∧ 0 < q (y i) ∧
        q (u i) = 0 ∧ q (v i) = 0 ∧ ¬ F.Adj (x i) (v i) ∧ ¬ F.Adj (u i) (y i)) ∧
      Function.Injective u ∧ Function.Injective v ∧
      (∀ z, demand x z ≤ q z ∧ demand y z ≤ q z) ∧
      (∑ z ∈ L, (q z - demand x z)) = (∑ z ∈ L, q z) - (∑ z ∈ Z, q z) ∧
      (∑ z ∈ Z, (q z - demand y z)) = (∑ z ∈ Z, q z) - (∑ z ∈ L, q z) := by
  obtain ⟨I, inst, x, y, size, requests, cap, remL, remZ⟩ := pair L Z q
  let ban (S : Finset V) (z : V) := (S.filter fun w => 0 < q w) ∪ F.neighborFinset z
  have count (S : Finset V) (z : V) : (ban S z).card ≤ (∑ w ∈ S, q w) + 2 * d := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · let P := S.filter fun w => 0 < q w
      calc
        P.card = ∑ _w ∈ P, 1 := by simp
        _ ≤ ∑ w ∈ P, q w := sum_le_sum fun _ hw => (mem_filter.mp hw).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    · rw [F.card_neighborFinset_eq_degree]
      exact low z
  have outside (S : Finset V) (z w : V) (hw : w ∈ S) (ok : w ∉ ban S z) :
      q w = 0 ∧ ¬ F.Adj z w := by
    constructor
    · by_contra nz
      exact ok (mem_union.mpr (.inl (mem_filter.mpr ⟨hw, Nat.pos_of_ne_zero nz⟩)))
    · intro adj
      exact ok (mem_union.mpr (.inr ((F.mem_neighborFinset z w).mpr adj)))
  have room (i : I) :
      ((ban L (y i)).card + (ban Z (x i)).card + 2 * Fintype.card I) * d < E.card := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right d ?_) big
    have := count L (y i)
    have := count Z (x i)
    omega
  obtain ⟨f, allowed, injU, injV⟩ :=
    helpers E left right (fun i => ban L (y i)) (fun i => ban Z (x i)) room
  refine ⟨I, inst, x, y, fun i => (f i).1, fun i => (f i).2, ?_, injU, injV, cap, remL, remZ⟩
  intro i
  obtain ⟨hx, hy, qx, qy⟩ := requests i
  obtain ⟨he, hu, hv⟩ := allowed i
  obtain ⟨ul, vz⟩ := loc _ he
  obtain ⟨qu, yu⟩ := outside L (y i) _ ul hu
  obtain ⟨qv, xv⟩ := outside Z (x i) _ vz hv
  exact ⟨hx, hy, he, qx, qy, qu, qv, xv, fun adj => yu adj.symm⟩

end TotalColoring.Restore
