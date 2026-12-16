import MultiTotalNext.RoundRestrict

/-! Initial small-set estimate for Lemma 7.5. Bound the contributions
from the copies independently and charge at most one artificial
incidence per vertex. -/

namespace MultiTotal.Factor

open Finset
open scoped Classical

variable {V E J : Type} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
    (G : Graph V E) {A B : Finset E} {d N : ℕ} {β : ℝ} (copy : V → J)

/-- A is obtained from the disjoint union B by removing at most two
incidences and adding at most one inter-copy incidence at each vertex. -/
structure Copies (A B : Finset E) : Prop where
  internal : ∀ e ∈ B, copy (G.a e) = copy (G.b e)
  external : ∀ e ∈ A, e ∉ B → copy (G.a e) ≠ copy (G.b e)
  extra : ∀ x, (G.star (A \ B) x).card ≤ 1
  deleted : ∀ x, (G.star (B \ A) x).card ≤ 2

omit [Fintype E] [Fintype J] in
theorem Copies.local_copy [Fintype V] (h : Copies G copy A B) (j : J) :
    Copy G A B (univ.filter fun x => copy x = j) := by
  refine ⟨fun x _ => h.extra x, fun x _ => h.deleted x, ?_⟩
  intro e he a b
  by_contra off
  exact h.external e he off ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)

theorem Copies.initial (h : Copies G copy A B)
    (gap : ∀ j (S : Finset V), (∀ x ∈ S, copy x = j) → S.card ≤ N →
      2 * count G B S ≤ (1 - β) * d * S.card) :
    Initial G A d N β := by
  intro S hs
  let T (j) := S.filter fun x => copy x = j
  have full : (∑ j, ((T j).card : ℝ)) = S.card := by
    rw [← Nat.cast_sum]
    simp [T, sum_card_fiberwise_eq_card_filter]
  have sub (j) : G.inside (T j) ∩ B =
      (G.inside S ∩ B).filter fun e => copy (G.a e) = j := by
    ext e
    by_cases he : e ∈ B
    · simp [Graph.inside, T, he, h.internal e he, and_assoc, and_left_comm, and_comm]
    · simp [he]
  have internal : (∑ j, count G B (T j)) = count G B S := by
    simp only [count, sub]
    rw [← Nat.cast_sum]
    have eq := sum_card_fiberwise_eq_card_filter (G.inside S ∩ B) univ (fun e => copy (G.a e))
    simp only [mem_univ, filter_true] at eq
    exact congrArg Nat.cast eq
  have base := sum_le_sum (s := univ) (fun j _ => gap j (T j)
    (fun _ hx => (mem_filter.mp hx).2) ((card_le_card (filter_subset _ _)).trans hs))
  rw [← mul_sum, ← mul_sum, full, internal] at base
  have extra := count_cap G (A \ B) S (fun x _ => h.extra x)
  rw [Nat.cast_one, one_mul] at extra
  have eq := count_sub G (show A ∩ B ⊆ A from inter_subset_left) S
  have diff : A \ (A ∩ B) = A \ B := by ext; simp
  rw [diff] at eq
  have mono : count G (A ∩ B) S ≤ count G B S :=
    Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl inter_subset_right))
  linarith only [base, extra, eq, mono]

end MultiTotal.Factor
