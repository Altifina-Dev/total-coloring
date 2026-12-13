import TotalColoring.RestoreExchangeData

/-! Count the distinct neighbors contributed by one family of links.
Either endpoint list may contain repeated entries. -/

namespace TotalColoring.Restore

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V I : Type} {G : SimpleGraph V} {u v : I → V} {a b : V}

theorem link.adj (h : link u v a b) (old : ∀ i, G.Adj (u i) (v i)) : G.Adj a b := by
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact old i
  · exact (old i).symm

theorem link.fresh (h : link u v a b) (new : ∀ i, ¬ G.Adj (u i) (v i)) : ¬ G.Adj a b := by
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact new i
  · exact fun e => new i e.symm

theorem link.separate {x y : I → V} (h : link u v a b)
    (left : ∀ i j, x j ≠ u i) (right : ∀ i j, x j ≠ v i) : ¬ link x y a b := by
  rintro ⟨j, hx⟩
  obtain ⟨i, h⟩ := h
  rcases h with hu | hu <;> rcases hx with hx | hx
  · exact left i j (hx.1.trans hu.1.symm)
  · exact right i j (hx.1.trans hu.2.symm)
  · exact right i j (hx.1.trans hu.2.symm)
  · exact left i j (hx.1.trans hu.1.symm)

variable [Fintype V] [DecidableEq V] [Fintype I]

def linkRow (u v : I → V) (z : V) := univ.filter (link u v z)

omit [DecidableEq V] [Fintype I] in
theorem mem_linkRow : b ∈ linkRow u v a ↔ link u v a b := by
  simp [linkRow]

theorem linkRow_card (sep : ∀ i j, u i ≠ v j)
    (inj : ∀ i j, u i = u j → v i = v j → i = j) (z : V) :
    (linkRow u v z).card =
      (univ.filter fun i => u i = z).card + (univ.filter fun i => v i = z).card := by
  let L := univ.filter fun i => u i = z
  let R := univ.filter fun i => v i = z
  have eq : linkRow u v z = L.image v ∪ R.image u := by
    ext w
    rw [mem_linkRow, mem_union, mem_image, mem_image]
    constructor
    · rintro ⟨i, ⟨h, e⟩ | ⟨e, h⟩⟩
      · exact .inl ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, e⟩
      · exact .inr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, e⟩
    · rintro (⟨i, hi, e⟩ | ⟨i, hi, e⟩)
      · exact ⟨i, .inl ⟨(mem_filter.mp hi).2, e⟩⟩
      · exact ⟨i, .inr ⟨e, (mem_filter.mp hi).2⟩⟩
  have dis : Disjoint (L.image v) (R.image u) := by
    refine disjoint_left.mpr ?_
    intro w hw hv
    obtain ⟨i, _, e⟩ := mem_image.mp hw
    obtain ⟨j, _, f⟩ := mem_image.mp hv
    exact sep j i (f.trans e.symm)
  have onL : Set.InjOn v (L : Set I) := by
    intro i hi j hj e
    exact inj i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e
  have onR : Set.InjOn u (R : Set I) := by
    intro i hi j hj e
    exact inj i j e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rw [eq, card_union_of_disjoint dis, card_image_iff.mpr onL, card_image_iff.mpr onR]

end
end TotalColoring.Restore
