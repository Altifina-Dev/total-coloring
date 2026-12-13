import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Fintype.EquivFin

/-! Section 5. Represent each unit of demand by a separate index.
Matching two lists of the same length leaves only the excess on the
side with greater total demand. -/

namespace TotalColoring.Restore

open Finset

variable {V : Type} [DecidableEq V]

def demand {I : Type} [Fintype I] (x : I → V) (v : V) :=
  (univ.filter fun i => x i = v).card

private theorem list_demand (S : Finset V) (q : V → ℕ) {n : ℕ}
    (le : n ≤ ∑ v ∈ S, q v) :
    ∃ x : Fin n → V, (∀ i, x i ∈ S ∧ 0 < q (x i)) ∧ (∀ v, demand x v ≤ q v) ∧
      (∑ v ∈ S, (q v - demand x v)) = (∑ v ∈ S, q v) - n := by
  let tokens (T : Finset V) := T.sigma fun v => (univ : Finset (Fin (q v)))
  have count (T : Finset V) : (tokens T).card = ∑ v ∈ T, q v := by
    simp [tokens, card_sigma]
  obtain ⟨pick⟩ : Nonempty (Fin n ↪ ↥(tokens S)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe, count]
      exact le)
  let x (i : Fin n) := (pick i).val.1
  have inside (i : Fin n) : x i ∈ S := (mem_sigma.mp (pick i).property).1
  have cap (v : V) : demand x v ≤ q v := by
    have size : (tokens {v}).card = q v := by rw [count, sum_singleton]
    rw [← size]
    apply card_le_card_of_injOn (fun i => (pick i).val)
    · intro i hi
      exact mem_sigma.mpr ⟨mem_singleton.mpr (mem_filter.mp hi).2, mem_univ _⟩
    · exact fun _ _ _ _ h => pick.injective (Subtype.ext h)
  refine ⟨x, fun i => ⟨inside i, (pick i).val.2.pos⟩, cap, ?_⟩
  have total : ∑ v ∈ S, demand x v = n := by
    unfold demand
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun i _ => inside i),
      card_univ, Fintype.card_fin]
  rw [sum_tsub_distrib S (fun v _ => cap v), total]

theorem pair (L Z : Finset V) (q : V → ℕ) :
    ∃ (I : Type) (_ : Fintype I) (x y : I → V),
      Fintype.card I = min (∑ v ∈ L, q v) (∑ v ∈ Z, q v) ∧
      (∀ i, x i ∈ L ∧ y i ∈ Z ∧ 0 < q (x i) ∧ 0 < q (y i)) ∧
      (∀ v, demand x v ≤ q v ∧ demand y v ≤ q v) ∧
      (∑ v ∈ L, (q v - demand x v)) = (∑ v ∈ L, q v) - (∑ v ∈ Z, q v) ∧
      (∑ v ∈ Z, (q v - demand y v)) = (∑ v ∈ Z, q v) - (∑ v ∈ L, q v) := by
  let n := min (∑ v ∈ L, q v) (∑ v ∈ Z, q v)
  obtain ⟨x, hx, cx, left⟩ := list_demand L q (n := n) (min_le_left _ _)
  obtain ⟨y, hy, cy, right⟩ := list_demand Z q (n := n) (min_le_right _ _)
  refine ⟨Fin n, inferInstance, x, y, Fintype.card_fin n,
    fun i => ⟨(hx i).1, (hy i).1, (hx i).2, (hy i).2⟩, fun v => ⟨cx v, cy v⟩, ?_, ?_⟩
  · rw [left]
    unfold n
    omega
  · rw [right]
    unfold n
    omega

end TotalColoring.Restore
