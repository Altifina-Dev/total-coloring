import MultiInc.SignedFlip

/-! Each affected core has two possible orientations. Choose a witness
for one of them and keep the other covered by the same exchange. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V I : Type} (P : Parts I V) [Fintype I]

theorem representatives (wants : I → Prop) :
    ∃ (J : Type) (_ : Fintype J) (rep : J → I),
      (∀ j, wants (rep j)) ∧
      (Pairwise fun a b => Disjoint (P.part (rep a) ∪ P.part (P.opposite (rep a)))
        (P.part (rep b) ∪ P.part (P.opposite (rep b)))) ∧
      ∀ i, wants i → ∃ j, i = rep j ∨ i = P.opposite (rep j) := by
  let sides (i : I) := ({i,P.opposite i} : Finset I)
  let family := (univ.filter wants).image sides
  have pick (j : ↥family) : ∃ i, wants i ∧ sides i = j.val := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp j.property
    exact ⟨i,(mem_filter.mp hi).2,eq⟩
  choose rep choose using pick
  have flip (i : I) : sides (P.opposite i) = sides i := by
    unfold sides
    rw [P.inv,pair_comm]
  refine ⟨↥family,inferInstance,rep,fun j => (choose j).1,?_,?_⟩
  · intro a b ne
    refine disjoint_left.mpr fun x ha hb => ne (Subtype.ext ?_)
    rw [← (choose a).2,← (choose b).2]
    rcases mem_union.mp ha with a|a <;> rcases mem_union.mp hb with b|b
    · rw [P.unique a b]
    · rw [P.unique a b,flip]
    · rw [← P.unique a b,flip]
    · rw [P.inv.injective (P.unique a b)]
  · intro i hi
    let j : ↥family := ⟨sides i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩
    have mem : i ∈ sides (rep j) := by
      rw [(choose j).2]
      exact mem_insert_self _ _
    exact ⟨j,by simpa only [sides,mem_insert,mem_singleton] using mem⟩

end
end MultiTotal.Stage
