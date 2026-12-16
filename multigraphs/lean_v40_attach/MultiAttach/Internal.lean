import MultiAttach.Blocks

/-!
Project the stars and the parallel classes onto the corresponding local
graphs. The equalities of name sets give the degree and bundle formulas.
-/

namespace MultiTotal.Attach

open Finset Graph
open scoped Classical

variable {V E : Type}

private theorem bundle_iff [Fintype E] {G : Graph V E} {x y : V} {e : E} :
    e ∈ G.bundle x y ↔ x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by
  rw [bundle,mem_filter,and_iff_right (mem_univ _)]

section

variable {I : Type} {C F : I → Type} (V : Type) (H : ∀ i, Graph (C i) (F i))
    [Fintype I] [∀ i, Fintype (F i)]

theorem blocks_star (i : I) (x : C i) :
    (blocks V H).star univ (node V C i x) =
      ((H i).star univ x).map (Function.Embedding.sigmaMk (β := F) i) := by
  ext e
  rw [mem_star,and_iff_right (mem_univ _),mem_map]
  constructor
  · obtain ⟨j,e⟩ := e
    intro he
    have eq := blocks_tag V H he
    subst j
    exact ⟨e,((H i).mem_star).mpr ⟨mem_univ _,(blocks_inc V H i x e).mp he⟩,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    exact (blocks_inc V H i x f).mpr (((H i).mem_star).mp hf).2

theorem blocks_degree (i : I) (x : C i) :
    (blocks V H).deg (node V C i x) = (H i).deg x := by
  rw [deg,blocks_star,card_map]
  rfl

theorem blocks_left (x : V) :
    (blocks V H).deg (.inl x) = 0 := by
  rw [deg,card_eq_zero]
  ext ⟨j,e⟩
  simp [Inc,node]

theorem blocks_bundle_names (i : I) (x y : C i) :
    (blocks V H).bundle (node V C i x) (node V C i y) =
      ((H i).bundle x y).map (Function.Embedding.sigmaMk (β := F) i) := by
  ext e
  rw [bundle_iff,mem_map]
  constructor
  · obtain ⟨j,e⟩ := e
    rintro ⟨ne,hx,hy⟩
    have eq := blocks_tag V H hx
    subst j
    exact ⟨e,bundle_iff.mpr ⟨fun h => ne (congrArg (node V C i) h),
      (blocks_inc V H i x e).mp hx,(blocks_inc V H i y e).mp hy⟩,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨ne,hx,hy⟩ := bundle_iff.mp hf
    exact ⟨(node V C i).injective.ne ne,(blocks_inc V H i x f).mpr hx,
      (blocks_inc V H i y f).mpr hy⟩

theorem blocks_bundle (i : I) (x y : C i) :
    ((blocks V H).bundle (node V C i x) (node V C i y)).card =
      ((H i).bundle x y).card := by
  rw [blocks_bundle_names,card_map]

end
end MultiTotal.Attach
