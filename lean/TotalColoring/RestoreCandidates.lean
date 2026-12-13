import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Count the candidate helper edges from the second side. A
minimum degree into the first side supplies the required total,
while the ambient degree bounds both endpoint multiplicities. -/

namespace TotalColoring.Restore

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

def candidates (G : SimpleGraph V) [DecidableRel G.Adj] (L Z : Finset V) :=
  univ.filter fun e : V × V => e.1 ∈ L ∧ e.2 ∈ Z ∧ G.Adj e.1 e.2

theorem candidates_ok (G : SimpleGraph V) [DecidableRel G.Adj] (L Z : Finset V) (q : V → ℕ)
    {d : ℕ} {a : ℝ} (low : ∀ x, G.degree x ≤ d) (size : 8 * (d : ℝ) ^ 2 < Z.card * a)
    (near : ∀ z ∈ Z, a ≤ ((G.neighborFinset z ∩ L).card : ℝ))
    (sl : (∑ x ∈ L, q x) ≤ d) (sz : (∑ x ∈ Z, q x) ≤ d) :
    (∀ x, ((candidates G L Z).filter fun e => e.1 = x).card ≤ d) ∧
    (∀ y, ((candidates G L Z).filter fun e => e.2 = y).card ≤ d) ∧
    (∀ e ∈ candidates G L Z, e.1 ∈ L ∧ e.2 ∈ Z ∧ G.Adj e.1 e.2) ∧
    (2 * (∑ v ∈ L, q v) + 2 * (∑ v ∈ Z, q v) + 4 * d) * d < (candidates G L Z).card := by
  let E := candidates G L Z
  have loc (e : V × V) (he : e ∈ E) : e.1 ∈ L ∧ e.2 ∈ Z ∧ G.Adj e.1 e.2 :=
    (mem_filter.mp he).2
  have cap (x : V) : (G.neighborFinset x).card ≤ d :=
    (G.card_neighborFinset_eq_degree x).le.trans (low x)
  refine ⟨?_, ?_, loc, ?_⟩
  · intro x
    refine le_trans ?_ (cap x)
    apply card_le_card_of_injOn Prod.snd
    · intro e he
      obtain ⟨mem, eq⟩ := mem_filter.mp he
      rw [← eq, mem_coe, G.mem_neighborFinset]
      exact (loc e mem).2.2
    · intro e he f hf eq
      exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) eq
  · intro y
    refine le_trans ?_ (cap y)
    apply card_le_card_of_injOn Prod.fst
    · intro e he
      obtain ⟨mem, eq⟩ := mem_filter.mp he
      rw [← eq, mem_coe, G.mem_neighborFinset]
      exact (loc e mem).2.2.symm
    · intro e he f hf eq
      exact Prod.ext eq ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  · have total : (∑ z ∈ Z, (G.neighborFinset z ∩ L).card) ≤ E.card := by
      calc
        _ ≤ ∑ z ∈ Z, (E.filter fun e => e.2 = z).card := by
          apply sum_le_sum
          intro z hz
          apply card_le_card_of_injOn (fun x => (x, z))
          · intro x hx
            obtain ⟨adj, hl⟩ := mem_inter.mp hx
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hl, hz,
              ((G.mem_neighborFinset z x).mp adj).symm⟩, rfl⟩
          · exact fun _ _ _ _ eq => congrArg Prod.fst eq
        _ ≤ E.card := by
          rw [sum_card_fiberwise_eq_card_filter E Z Prod.snd]
          exact card_filter_le _ _
    have enough : 8 * d ^ 2 < E.card := by
      apply (Nat.cast_lt (α := ℝ)).mp
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      refine size.trans_le ?_
      calc
        _ = ∑ _z ∈ Z, a := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ Z, ((G.neighborFinset z ∩ L).card : ℝ) := sum_le_sum near
        _ ≤ _ := by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr total
    refine lt_of_le_of_lt ?_ enough
    rw [show 8 * d ^ 2 = 8 * d * d by ring]
    exact Nat.mul_le_mul_right d (by omega)

end TotalColoring.Restore
