import TotalColoring.EvenHostTests

/-! A vertex belongs to the neighborhoods of its neighbors and
to at most one replacement graph. Coincident tests are counted only
once. -/

namespace TotalColoring.EvenHost

open SimpleGraph Finset
open scoped Classical

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : I → Type} [∀ i, Fintype (B i)] {d : ℕ}

omit [DecidableEq V] in
private theorem test_cases {E : ∀ i, B i ↪ V} {Y : Finset V} (hy : Y ∈ tests G E) :
    (∃ x, G.neighborFinset x = Y) ∨ ∃ i, univ.map (E i) = Y := by
  simpa only [tests, mem_union, mem_image, mem_univ, true_and] using hy

theorem test_load (E : ∀ i, B i ↪ V) (reg : G.IsRegularOfDegree d) (hd : 1 ≤ d)
    (sep : Host.Separate E) (v : V) :
    ((tests G E).filter fun Y => v ∈ Y).card ≤ 2 * d := by
  let N := (G.neighborFinset v).image fun x => G.neighborFinset x
  let P := (univ.image fun i => univ.map (E i)).filter fun Y => v ∈ Y
  have sub : ((tests G E).filter fun Y => v ∈ Y) ⊆ N ∪ P := by
    intro Y hY
    obtain ⟨test, hit⟩ := mem_filter.mp hY
    rcases test_cases test with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · rw [mem_neighborFinset] at hit
      exact mem_union_left _ (mem_image.mpr ⟨x, (mem_neighborFinset _ _ _).mpr hit.symm, rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, hit⟩)
  have small : N.card ≤ d := by
    refine card_image_le.trans_eq ?_
    rw [card_neighborFinset_eq_degree, reg v]
  have one : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro Y hY Z hZ
    obtain ⟨a, y⟩ := mem_filter.mp hY
    obtain ⟨b, z⟩ := mem_filter.mp hZ
    obtain ⟨i, _, rfl⟩ := mem_image.mp a
    obtain ⟨j, _, rfl⟩ := mem_image.mp b
    obtain ⟨x, _, hx⟩ := mem_map.mp y
    obtain ⟨w, _, hw⟩ := mem_map.mp z
    obtain rfl := sep i j x w (hx.trans hw.symm)
    rfl
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    ((Nat.add_le_add small one).trans (by omega))

end TotalColoring.EvenHost
