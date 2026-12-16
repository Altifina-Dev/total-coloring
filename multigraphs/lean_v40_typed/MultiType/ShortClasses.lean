import TotalColoring.SlotsLargeVertex

/-! Each independent pair gives one class. The vertices not
covered by a pair give the singleton classes. -/

namespace MultiTotal.Slots.Short

open Finset TotalColoring
open scoped Classical
noncomputable section

variable {V X : Type}

structure Classes (H : SimpleGraph V) (S : Finset V) (X : Type) where
  U : X → Finset V
  inside : ∀ i, U i ⊆ S
  apart : Pairwise fun i j => Disjoint (U i) (U j)
  cover : ∀ x ∈ S, ∃ i, x ∈ U i
  positive : ∀ i, (U i).Nonempty
  small : ∀ i, (U i).card ≤ 2
  independent : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ¬H.Adj x y

theorem classes {H : SimpleGraph V} (S : Finset V) (M : IndependentPairs H)
    (inside : M.paired ⊆ S) :
    ∃ (X : Type) (_ : Fintype X), Fintype.card X = S.card - M.t ∧
      Nonempty (Classes H S X) := by
  let R := S \ M.paired
  let U : Fin M.t ⊕ ↥R → Finset V
    | .inl i => {M.ends (i,false), M.ends (i,true)}
    | .inr x => {x.val}
  have pair (x : V) (i : Fin M.t) : x ∈ U (.inl i) ↔ ∃ b, x = M.ends (i,b) := by
    simp [U,Bool.exists_bool]
  have single (x : V) (i : R) : x ∈ U (.inr i) ↔ x = i.val := mem_singleton
  have two : M.paired.card = 2*M.t := by
    rw [IndependentPairs.paired,card_image_of_injective _ M.ends.injective,card_univ,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
  have order : M.paired.card ≤ S.card := card_le_card inside
  refine ⟨Fin M.t ⊕ ↥R,inferInstance,?_,⟨⟨U,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    unfold R
    rw [card_sdiff_of_subset inside]
    omega
  · rintro (i | i) x hx
    · obtain ⟨b,rfl⟩ := (pair x i).mp hx
      exact inside (M.mem_paired i b)
    · rw [(single x i).mp hx]
      exact (mem_sdiff.mp i.property).1
  · intro i j ne
    refine disjoint_left.mpr fun x hx hy => ?_
    cases i with
    | inl i =>
      obtain ⟨b,rfl⟩ := (pair x i).mp hx
      cases j with
      | inl j =>
        obtain ⟨b',eq⟩ := (pair _ j).mp hy
        exact ne (congrArg Sum.inl (congrArg Prod.fst (M.ends.injective eq)))
      | inr j =>
        exact (mem_sdiff.mp j.property).2 ((single _ j).mp hy ▸ M.mem_paired i b)
    | inr i =>
      have eq := (single x i).mp hx
      cases j with
      | inl j =>
        obtain ⟨b,rfl⟩ := (pair x j).mp hy
        exact (mem_sdiff.mp i.property).2 (eq ▸ M.mem_paired j b)
      | inr j => exact ne (congrArg Sum.inr (Subtype.ext (eq.symm.trans ((single x j).mp hy))))
  · intro x hx
    by_cases h : x ∈ M.paired
    · obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp h
      exact ⟨.inl i,(pair _ i).mpr ⟨b,rfl⟩⟩
    exact ⟨.inr ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩,mem_singleton.mpr rfl⟩
  · rintro (i | i)
    · exact ⟨_,(pair _ i).mpr ⟨false,rfl⟩⟩
    · exact ⟨_,(single _ i).mpr rfl⟩
  · rintro (i | i)
    · exact (card_insert_le _ _).trans (by simp)
    · simp [U]
  · rintro (i | i) x hx y hy adj
    · obtain ⟨b,rfl⟩ := (pair x i).mp hx
      obtain ⟨b',rfl⟩ := (pair y i).mp hy
      cases b <;> cases b'
      · exact adj.ne rfl
      · exact M.nonedge i adj
      · exact M.nonedge i adj.symm
      · exact adj.ne rfl
    · exact adj.ne (((single x i).mp hx).trans ((single y i).mp hy).symm)

end
end MultiTotal.Slots.Short
