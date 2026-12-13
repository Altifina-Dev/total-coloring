import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! Reserve one helper edge per request. Each forbidden endpoint
rules out at most d edges. Previously chosen edges forbid one more
endpoint on each side per request. -/

namespace TotalColoring.Restore

open Finset

variable {V I : Type} [DecidableEq V]

private theorem avoid_endpoints (E : Finset (V × V)) {d : ℕ}
    (left : ∀ x, (E.filter fun e => e.1 = x).card ≤ d)
    (right : ∀ y, (E.filter fun e => e.2 = y).card ≤ d)
    (U T : Finset V) (size : (U.card + T.card) * d < E.card) :
    ∃ e ∈ E, e.1 ∉ U ∧ e.2 ∉ T := by
  have blocked (f : V × V → V) (S : Finset V)
      (cap : ∀ x, (E.filter fun e => f e = x).card ≤ d) :
      (E.filter fun e => f e ∈ S).card ≤ S.card * d := by
    rw [← sum_card_fiberwise_eq_card_filter E S f]
    exact (sum_le_sum (s := S) (fun x _ => cap x)).trans_eq (by simp)
  have short : ((E.filter fun e => e.1 ∈ U) ∪ (E.filter fun e => e.2 ∈ T)).card < E.card := by
    rw [add_mul] at size
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add (blocked Prod.fst U left) (blocked Prod.snd T right))) size
  obtain ⟨e, he, ok⟩ := exists_mem_notMem_of_card_lt_card short
  exact ⟨e, he, fun h => ok (mem_union.mpr (.inl (mem_filter.mpr ⟨he, h⟩))),
    fun h => ok (mem_union.mpr (.inr (mem_filter.mpr ⟨he, h⟩)))⟩

theorem helpers [Fintype I] (E : Finset (V × V)) {d : ℕ}
    (left : ∀ x, (E.filter fun e => e.1 = x).card ≤ d)
    (right : ∀ y, (E.filter fun e => e.2 = y).card ≤ d)
    (A B : I → Finset V)
    (big : ∀ i, ((A i).card + (B i).card + 2 * Fintype.card I) * d < E.card) :
    ∃ f : I → V × V, (∀ i, f i ∈ E ∧ (f i).1 ∉ A i ∧ (f i).2 ∉ B i) ∧
      Function.Injective (fun i => (f i).1) ∧ Function.Injective (fun i => (f i).2) := by
  classical
  have extend (S : Finset I) : ∃ f : I → V × V,
      (∀ i ∈ S, f i ∈ E ∧ (f i).1 ∉ A i ∧ (f i).2 ∉ B i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i).1 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2 := by
    induction S using Finset.induction_on with
    | empty =>
      have nonempty (i : I) := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (big i))
      exact ⟨fun i => (nonempty i).choose, by simp⟩
    | @insert i S fresh ih =>
      obtain ⟨f, good, sep⟩ := ih
      let U := A i ∪ S.image (fun j => (f j).1)
      let T := B i ∪ S.image (fun j => (f j).2)
      have cap : U.card + T.card ≤ (A i).card + (B i).card + 2 * Fintype.card I := by
        have u : U.card ≤ (A i).card + S.card :=
          (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
        have t : T.card ≤ (B i).card + S.card :=
          (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
        have := card_le_univ S
        omega
      obtain ⟨e, he, hu, ht⟩ := avoid_endpoints E left right U T
        (lt_of_le_of_lt (Nat.mul_le_mul_right d cap) (big i))
      have distinct (j : I) (hj : j ∈ S) : e.1 ≠ (f j).1 ∧ e.2 ≠ (f j).2 :=
        ⟨fun eq => hu (mem_union.mpr (.inr (mem_image.mpr ⟨j, hj, eq.symm⟩))),
          fun eq => ht (mem_union.mpr (.inr (mem_image.mpr ⟨j, hj, eq.symm⟩)))⟩
      let g := Function.update f i e
      have new : g i = e := Function.update_self ..
      have old (j : I) (hj : j ∈ S) : g j = f j :=
        Function.update_of_ne (show j ≠ i from fun eq => fresh (eq ▸ hj)) ..
      refine ⟨g, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | past
        · rw [new]
          exact ⟨he, fun h => hu (mem_union.mpr (.inl h)), fun h => ht (mem_union.mpr (.inl h))⟩
        · rw [old j past]
          exact good j past
      · intro j hj k hk ne
        rcases mem_insert.mp hj with rfl | a <;> rcases mem_insert.mp hk with rfl | b
        · exact (ne rfl).elim
        · rw [new, old k b]
          exact distinct k b
        · rw [old j a, new]
          exact ⟨Ne.symm (distinct j a).1, Ne.symm (distinct j a).2⟩
        · rw [old j a, old k b]
          exact sep j a k b ne
  obtain ⟨f, good, sep⟩ := extend univ
  refine ⟨f, fun i => good i (mem_univ i), ?_, ?_⟩
  · intro i j eq
    by_contra ne
    exact (sep i (mem_univ _) j (mem_univ _) ne).1 eq
  · intro i j eq
    by_contra ne
    exact (sep i (mem_univ _) j (mem_univ _) ne).2 eq

end TotalColoring.Restore
