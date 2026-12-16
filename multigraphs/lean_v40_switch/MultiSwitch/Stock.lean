import MultiSwitch.Slots

/-! Names available for virtual exchanges. Every pair not yet
issued between opposite shores has an available name. Once a pair
is used it stays forbidden even if the corresponding edge is deleted. -/

namespace MultiTotal.Switch

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} {G : Graph V E} {W S U : Finset E} {L Z : I → Finset V}

def pair (L Z : I → Finset V) (x y : V) :=
  ∃ i, (x ∈ L i ∧ y ∈ Z i) ∨ (y ∈ L i ∧ x ∈ Z i)

structure Stock (G : Graph V E) (W S : Finset E) (L Z : I → Finset V) : Prop where
  dis : Disjoint W S
  unique : ∀ x, Set.InjOn (G.other x) ↑(G.star S x)
  all : ∀ x y, (G.view S).Adj x y ↔ ¬(G.view W).Adj x y ∧ pair L Z x y

theorem Stock.cover (h : Stock G W S L Z) (H : SimpleGraph V)
    (fresh : ∀ x y, H.Adj x y → ¬(G.view W).Adj x y ∧ pair L Z x y) :
    H ≤ G.view S := fun x y hxy => (h.all x y).mpr (fresh x y hxy)

variable [DecidableEq E]

theorem Stock.issue (h : Stock G W S L Z) (remove : ∀ x y, (G.view (S \ U)).Adj x y ↔ (G.view S).Adj x y ∧ ¬(G.view U).Adj x y) :
    Stock G (W ∪ U) (S \ U) L Z := by
  refine ⟨?_,slots_mono G h.unique sdiff_subset,?_⟩
  · refine disjoint_left.mpr ?_
    intro e he hd
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hd
    exact (mem_union.mp he).elim (fun hw => disjoint_left.mp h.dis hw hs) hu
  · intro x y
    have eq : (G.view (W ∪ U)).Adj x y ↔ (G.view W).Adj x y ∨ (G.view U).Adj x y := by
      constructor
      · rintro ⟨e,he,hxy⟩
        rcases mem_union.mp he with w | u
        · exact Or.inl ⟨e,w,hxy⟩
        · exact Or.inr ⟨e,u,hxy⟩
      · rintro (⟨e,he,hxy⟩ | ⟨e,he,hxy⟩)
        · exact ⟨e,mem_union_left _ he,hxy⟩
        · exact ⟨e,mem_union_right _ he,hxy⟩
    rw [remove,h.all,eq]
    tauto

end
end MultiTotal.Switch
