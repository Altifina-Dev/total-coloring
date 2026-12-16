import MultiMain.Capacity

/-! Recover the edge names after projecting. Give each unordered pair
one orientation and inject its set of colors into its original bundle.
Thus projection remembers all allowable uses of a parallel pair. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Round
open scoped Classical
noncomputable section

variable {V E : Type} {r : ℕ} [Fintype V] [Fintype E]

omit [Fintype V] in
theorem bundle_joins (G : Graph V E) {e : E} {x y : V}
    (h : e ∈ G.bundle x y) : G.Joins e x y := by
  obtain ⟨_,ne,a,b⟩ := mem_filter.mp h
  unfold Inc at a b
  unfold Joins
  grind

theorem allocate (G : Graph V E) (M : Fin r → SimpleGraph V)
    (thin : ∀ i, Thin (M i)) (cap : ∀ x y, times M x y ≤ (G.bundle x y).card) :
    ∃ R : Fin r → Finset E, (∀ i, G.Matching (R i)) ∧
      (Pairwise fun i j => Disjoint (R i) (R j)) ∧ ∀ i, G.view (R i) = M i := by
  let rank := Fintype.equivFin V
  let row (x y : V) := univ.filter fun i => (M i).Adj x y
  have fit (x y : V) : Nonempty (↥(row x y) ↪ ↥(G.bundle x y)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,Fintype.card_coe]
    exact cap x y
  let f (x y : V) := (fit x y).some
  let R (i : Fin r) := univ.filter fun e => ∃ x y, rank x < rank y ∧
    ∃ h : i ∈ row x y, (f x y ⟨i,h⟩).val = e
  have ends (i) (e) (he : e ∈ R i) :
      ∃ x y, rank x < rank y ∧ (M i).Adj x y ∧ G.Joins e x y ∧
        ∃ h : i ∈ row x y, (f x y ⟨i,h⟩).val = e := by
    obtain ⟨_,x,y,lt,h,rfl⟩ := mem_filter.mp he
    exact ⟨x,y,lt,(mem_filter.mp h).2,bundle_joins G (f x y ⟨i,h⟩).property,h,rfl⟩
  have line {x y u v : V} (lt : rank x < rank y) (le : rank u < rank v)
      (eq : (x = u ∧ y = v) ∨ (x = v ∧ y = u)) : x = u ∧ y = v := by
    rcases eq with e | ⟨rfl,rfl⟩
    · exact e
    · exact (lt_asymm lt le).elim
  have realize (i) {x y} (a : (M i).Adj x y) (lt : rank x < rank y) :
      (G.view (R i)).Adj x y := by
    have h : i ∈ row x y := mem_filter.mpr ⟨mem_univ _,a⟩
    exact ⟨(f x y ⟨i,h⟩).val,mem_filter.mpr ⟨mem_univ _,x,y,lt,h,rfl⟩,
      bundle_joins G (f x y ⟨i,h⟩).property⟩
  refine ⟨R,?_,?_,?_⟩
  · intro i z
    apply card_le_one.mpr
    intro e he g hg
    obtain ⟨em,ei⟩ := G.mem_star.mp he
    obtain ⟨gm,gi⟩ := G.mem_star.mp hg
    obtain ⟨x,y,lt,xy,xe,h,rfl⟩ := ends i e em
    obtain ⟨u,v,le,uv,ug,k,rfl⟩ := ends i g gm
    have incl : x = z ∨ y = z := by unfold Joins at xe; unfold Inc at ei; grind
    have incl' : u = z ∨ v = z := by unfold Joins at ug; unfold Inc at gi; grind
    have eq : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
      rcases incl with rfl | rfl <;> rcases incl' with rfl | rfl
      · exact Or.inl ⟨rfl,thin i _ _ _ xy uv⟩
      · exact Or.inr ⟨rfl,thin i _ _ _ xy uv.symm⟩
      · exact Or.inr ⟨thin i _ _ _ xy.symm uv,rfl⟩
      · exact Or.inl ⟨thin i _ _ _ xy.symm uv.symm,rfl⟩
    obtain ⟨rfl,rfl⟩ := line lt le eq
    rfl
  · intro i j ne
    apply disjoint_left.mpr
    intro e he hj
    obtain ⟨x,y,lt,_,xe,h,eh⟩ := ends i e he
    obtain ⟨u,v,le,_,ue,k,ek⟩ := ends j e hj
    obtain ⟨rfl,rfl⟩ := line lt le (by unfold Joins at xe ue; grind)
    exact ne (congrArg Subtype.val ((f x y).injective (Subtype.ext (eh.trans ek.symm))))
  · intro i
    ext x y
    constructor
    · rintro ⟨e,he,h⟩
      obtain ⟨u,v,_,uv,j,_⟩ := ends i e he
      have vu := uv.symm
      unfold Joins at h j
      grind
    · intro a
      rcases lt_or_gt_of_ne (rank.injective.ne a.ne) with lt | gt
      · exact realize i a lt
      · exact (realize i a.symm gt).symm

end
end MultiTotal.Stage
