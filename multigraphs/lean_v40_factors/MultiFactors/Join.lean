import MultiFactors.Margins

/-! Reassemble the two subfamilies after a halving. The resulting
family partitions the trimmed graph exactly, including all names
that are not selected in any matching. -/

namespace MultiTotal.Division

open Finset
open scoped Classical

variable {E : Type} [DecidableEq E]

theorem join_halves {n : ℕ} (H : Finset E → Prop) {A B : Finset E}
    (sub : B ⊆ A) (L R : Fin (2^n) → Finset E)
    (left : ∀ i, H (L i)) (right : ∀ i, H (R i))
    (lp : Pairwise fun i j => Disjoint (L i) (L j))
    (rp : Pairwise fun i j => Disjoint (R i) (R j))
    (ls : univ.biUnion L = B) (rs : univ.biUnion R = A \ B) :
    ∃ F : Fin (2^(n+1)) → Finset E, (∀ i, H (F i)) ∧
      (Pairwise fun i j => Disjoint (F i) (F j)) ∧ univ.biUnion F = A := by
  let e : Fin (2^(n+1)) ≃ (Fin (2^n) ⊕ Fin (2^n)) :=
    Fintype.equivOfCardEq (by simp [pow_succ,mul_two])
  let J := Sum.elim L R
  have one (i) : H (J i) := by
    cases i with
    | inl i => exact left i
    | inr i => exact right i
  have separate (i j) : Disjoint (L i) (R j) := by
    have le : L i ⊆ B := by rw [← ls]; exact subset_biUnion_of_mem L (mem_univ i)
    have re : R j ⊆ A \ B := by rw [← rs]; exact subset_biUnion_of_mem R (mem_univ j)
    exact disjoint_left.mpr fun _ hl hr => (mem_sdiff.mp (re hr)).2 (le hl)
  have pair : Pairwise fun i j => Disjoint (J i) (J j) := by
    rintro (i|i) (j|j) ne
    · exact lp (fun h => ne (congrArg Sum.inl h))
    · exact separate i j
    · exact (separate j i).symm
    · exact rp (fun h => ne (congrArg Sum.inr h))
  refine ⟨J ∘ e,fun i => one (e i),fun i j ne => pair (e.injective.ne ne),?_⟩
  have eq : univ.biUnion (J ∘ e) = univ.biUnion L ∪ univ.biUnion R := by
    ext x
    simp only [mem_biUnion, mem_union, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i,hi⟩
      cases h : e i with
      | inl j => exact Or.inl ⟨j,by rw [h] at hi; exact hi⟩
      | inr j => exact Or.inr ⟨j,by rw [h] at hi; exact hi⟩
    · rintro (⟨j,h⟩|⟨j,h⟩)
      · exact ⟨e.symm (.inl j), by rw [e.apply_symm_apply]; exact h⟩
      · exact ⟨e.symm (.inr j), by rw [e.apply_symm_apply]; exact h⟩
  rw [eq,ls,rs,union_comm,sdiff_union_of_subset sub]

end MultiTotal.Division
