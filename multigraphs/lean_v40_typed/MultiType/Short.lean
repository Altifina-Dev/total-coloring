import MultiType.ShortClasses
import MultiType.ShortHall
import MultiType.ShortParity

/-! Ordinary parts smaller than the palette in Theorem 5.8.
The independent pairs give enough room to discard the heavily
forbidden colors and to control the remaining odd supports. -/

namespace MultiTotal.Slots

open Finset TotalColoring
open scoped Classical

variable {V C : Type} [Fintype C] [DecidableEq C]

theorem short (H : SimpleGraph V) (S : Finset V) (bad : V → Finset C)
    (h : C → ℕ) (M : IndependentPairs H) (F : Finset C) {d : ℕ} {b : ℝ}
    (inside : M.paired ⊆ S) (small : S.card < Fintype.card C)
    (enough : Fintype.card C ≤ 2*(S.card-M.t)) (few : F.card ≤ M.t)
    (col : ∀ c ∉ F, ((S.filter fun x => c ∈ bad x).card:ℝ) ≤ d/100)
    (row : ∀ x ∈ S, ((bad x).card:ℝ) ≤ b/2)
    (room : b + (d:ℝ)/100 ≤ ((S.card-M.t : ℕ):ℝ)) :
    ∃ f : V → C, (∀ x ∈ S, f x ∉ bad x) ∧
      (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → f x ≠ f y) ∧
      (∀ c, (S.filter fun x => f x = c).card ≤ 2) ∧
      (Ordinary.columns S.card (fun c => h c + (S.filter fun x => f x = c).card)).card ≤
        S.card := by
  obtain ⟨W,clear,size,fit⟩ := Short.select (Ordinary.columns S.card h) F small enough few
  obtain ⟨X,fin,count,⟨p⟩⟩ := Short.classes S M inside
  obtain ⟨g,avoid⟩ := Short.assign S p.U bad W (count.trans size.symm)
    p.inside p.apart p.positive p.small
    (fun c hc => col c (mem_sdiff.mp (clear hc)).2) row (by rw [count]; exact room)
  choose i mem using p.cover
  have pos : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let f (x : V) := if hx : x ∈ S then (g (i x hx)).val else Classical.choice pos
  have placed (j : X) (x : V) (hx : x ∈ p.U j) : f x = (g j).val := by
    have hs := p.inside j hx
    have same : i x hs = j := by
      by_contra ne
      exact disjoint_left.mp (p.apart ne) (mem x hs) hx
    simp only [f,dite_eq_left hs,same]
  have seen : S.image f = W := by
    ext c
    constructor
    · intro hc
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
      rw [placed _ _ (mem x hx)]
      exact (g _).property
    · intro hc
      obtain ⟨j,hj⟩ := g.surjective ⟨c,hc⟩
      obtain ⟨x,hx⟩ := p.positive j
      exact mem_image.mpr ⟨x,p.inside j hx,(placed j x hx).trans (congrArg Subtype.val hj)⟩
  have cap (c : C) : (S.filter fun x => f x = c).card ≤ 2 := by
    by_cases hc : c ∈ W
    · obtain ⟨j,hj⟩ := g.surjective ⟨c,hc⟩
      refine (card_le_card ?_).trans (p.small j)
      intro x hx
      obtain ⟨hs,eq⟩ := mem_filter.mp hx
      have same : i x hs = j := by
        apply g.injective
        rw [hj]
        exact Subtype.ext ((placed _ _ (mem x hs)).symm.trans eq)
      exact same ▸ mem x hs
    · have eq : (S.filter fun x => f x = c) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => hc ?_
        rw [← seen]
        exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
      simp [eq]
  refine ⟨f,?_,?_,cap,Short.parity S f h W seen cap fit⟩
  · intro x hx
    rw [placed _ _ (mem x hx)]
    exact avoid _ _ (mem x hx)
  · intro x hx y hy adj same
    rw [placed _ _ (mem x hx),placed _ _ (mem y hy)] at same
    have eq := g.injective (Subtype.ext same)
    exact p.independent _ _ (mem x hx) _ (eq.symm ▸ mem y hy) adj

end MultiTotal.Slots
