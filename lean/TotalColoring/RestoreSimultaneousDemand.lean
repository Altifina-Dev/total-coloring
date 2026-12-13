import TotalColoring.RestorePair
import Mathlib.Data.Fintype.BigOperators

/-! Join the local request lists by a dependent sum. A vertex in
one block receives no requests from the others. -/

namespace TotalColoring.Restore.Blocks

open Finset
open scoped Classical

variable {V K : Type} {I : K → Type} {L Z : K → Finset V}

def join (x : ∀ i, I i → V) (a : Σ i, I i) := x a.1 a.2

private theorem index (sep : Pairwise fun i j => Disjoint (L i) (L j))
    {i j : K} {z : V} (hi : z ∈ L i) (hj : z ∈ L j) : i = j :=
  by_contra fun ne => disjoint_left.mp (sep ne) hi hj

theorem injective (sep : Pairwise fun i j => Disjoint (L i) (L j))
    {u : ∀ i, I i → V} (loc : ∀ i j, u i j ∈ L i) (inj : ∀ i, Function.Injective (u i)) :
    Function.Injective (join u) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ eq
  change u i a = u j b at eq
  obtain rfl := index sep (loc i a) (eq.symm ▸ loc j b)
  rw [inj i eq]

variable [Fintype K] [∀ i, Fintype (I i)] [DecidableEq V]

private theorem at_block (sep : Pairwise fun i j => Disjoint (L i) (L j))
    {x : ∀ i, I i → V} (loc : ∀ i j, x i j ∈ L i) {z : V} {i : K} (hz : z ∈ L i) :
    demand (join x) z = demand (x i) z := by
  symm
  unfold demand
  apply card_bij (fun j _ => (⟨i, j⟩ : Σ l, I l))
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
  · intro j _ k _ eq
    exact eq_of_heq (Sigma.mk.inj eq).2
  · rintro ⟨l, k⟩ h
    have eq : x l k = z := (mem_filter.mp h).2
    have same := index sep hz (eq ▸ loc l k)
    subst l
    exact ⟨k, mem_filter.mpr ⟨mem_univ _, eq⟩, rfl⟩

private theorem outside {x : ∀ i, I i → V} (loc : ∀ i j, x i j ∈ L i)
    {z : V} (out : ∀ i, z ∉ L i) : demand (join x) z = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨i, j⟩ h
  have eq : x i j = z := (mem_filter.mp h).2
  exact out i (eq ▸ loc i j)

theorem totals (sepL : Pairwise fun i j => Disjoint (L i) (L j))
    (sepZ : Pairwise fun i j => Disjoint (Z i) (Z j)) (sep : ∀ i j, Disjoint (L i) (Z j))
    {x y : ∀ i, I i → V} (xl : ∀ i j, x i j ∈ L i) (yr : ∀ i j, y i j ∈ Z i)
    (q : V → ℕ) (cap : ∀ i z, demand (x i) z ≤ q z ∧ demand (y i) z ≤ q z) :
    (∀ z, demand (join x) z + demand (join y) z ≤ q z) ∧
    (∀ i z, z ∈ L i → demand (join x) z + demand (join y) z = demand (x i) z) ∧
    (∀ i z, z ∈ Z i → demand (join x) z + demand (join y) z = demand (y i) z) := by
  have left (i z) (hz : z ∈ L i) :
      demand (join x) z + demand (join y) z = demand (x i) z := by
    have out (j) : z ∉ Z j := disjoint_left.mp (sep i j) hz
    rw [at_block sepL xl hz, outside yr out, add_zero]
  have right (i z) (hz : z ∈ Z i) :
      demand (join x) z + demand (join y) z = demand (y i) z := by
    have out (j) : z ∉ L j := disjoint_right.mp (sep j i) hz
    rw [at_block sepZ yr hz, outside xl out, zero_add]
  refine ⟨?_, left, right⟩
  intro z
  by_cases a : ∃ i, z ∈ L i
  · obtain ⟨i, hi⟩ := a
    exact (left i z hi).trans_le (cap i z).1
  by_cases b : ∃ i, z ∈ Z i
  · obtain ⟨i, hi⟩ := b
    exact (right i z hi).trans_le (cap i z).2
  rw [outside xl (not_exists.mp a), outside yr (not_exists.mp b)]
  exact Nat.zero_le _

end TotalColoring.Restore.Blocks
