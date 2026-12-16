import MultiTotal.Assembly

/-! Section 5.6 and the final assembly for fixed multiplicity. On a
regular host, deleting the exterior colors, vertex color and one unused
color gives the exact degree and row omission formulas. -/

namespace MultiTotal

open Finset
open scoped Classical

variable {V E : Type} {G : Graph V E} {q : ℕ}

namespace RetainedCore

variable (C : RetainedCore G q)

theorem degree_eq_host (x : ↥C.vertices) :
    C.graph.deg x = (G.star C.edges x.val).card := by
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact G.mem_star.mpr ⟨e.property, (C.inc_iff x e).mp (C.graph.mem_star.mp he).2⟩
  · intro e _ e' _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨h, inc⟩ := G.mem_star.mp he
    exact ⟨⟨e, h⟩, C.graph.mem_star.mpr ⟨mem_univ _, (C.inc_iff _ _).mpr inc⟩, rfl⟩

private theorem bundle_iff [Fintype E] {x y : V} {e : E} :
    e ∈ G.bundle x y ↔ x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by
  rw [Graph.bundle, mem_filter, and_iff_right (mem_univ _)]

theorem mu_le [Fintype V] [Fintype E] : C.graph.mu ≤ G.mu := by
  refine Finset.sup_le fun x _ => Finset.sup_le fun y _ => le_trans ?_ (G.bundle_le x.val y.val)
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro e he
  obtain ⟨ne, a, b⟩ := bundle_iff.mp he
  exact bundle_iff.mpr ⟨fun h => ne (Subtype.ext h),
    (C.inc_iff x e).mp a, (C.inc_iff y e).mp b⟩

end RetainedCore

namespace CoreAssembly

variable [Fintype E] (A : CoreAssembly G q)

/-- At a core vertex, every uncolored incident edge lies in that same core. -/
theorem degree_split (i : A.I) (x : ↥(A.core i).vertices) :
    G.deg x.val = (G.star A.exterior x.val).card + (A.core i).graph.deg x := by
  have split : G.star univ x.val = G.star A.exterior x.val ∪ G.star (A.core i).edges x.val := by
    ext e
    simp only [G.mem_star, mem_univ, true_and, mem_union]
    constructor
    · intro he
      by_cases h : e ∈ A.exterior
      · exact Or.inl ⟨h, he⟩
      obtain ⟨j, hj⟩ := (A.partition e).mp h
      have eq := A.disjoint i j x.val x.property ((A.core j).vertex_of_inc hj he)
      subst j
      exact Or.inr ⟨hj, he⟩
    · exact fun h => h.elim And.right And.right
  have disj : Disjoint (G.star A.exterior x.val) (G.star (A.core i).edges x.val) := by
    refine disjoint_left.mpr fun e he hi => ?_
    exact (A.partition e).mpr ⟨i, (G.mem_star.mp hi).1⟩ (G.mem_star.mp he).1
  rw [Graph.deg, split, card_union_of_disjoint disj, (A.core i).degree_eq_host x]

/-- At x the color z is available, distinct from the vertex color, and
left unused. All colors remaining after these deletions form the palette. -/
def Deleted (i : A.I) (x : ↥(A.core i).vertices) : Prop :=
  ∃ z < q, A.vertex x.val ≠ z ∧
    (∀ e ∈ A.exterior, G.Inc x.val e → A.edge e ≠ z) ∧
    ((A.core i).palette x).image Fin.val =
      range q \ insert z (insert (A.vertex x.val) ((G.star A.exterior x.val).image A.edge))

theorem palette_counts (i : A.I) (x : ↥(A.core i).vertices) (degree : q = G.deg x.val + 2)
    (deleted : A.Deleted i x) :
    ((A.core i).palette x).card = (A.core i).graph.deg x ∧
    q - ((A.core i).palette x).card = (G.star A.exterior x.val).card + 2 := by
  obtain ⟨z, hz, ne, free, eq⟩ := deleted
  let B := (G.star A.exterior x.val).image A.edge
  have sub : insert z (insert (A.vertex x.val) B) ⊆ range q := by
    refine insert_subset (mem_range.mpr hz) (insert_subset (mem_range.mpr (A.vertices.1 _)) ?_)
    exact image_subset_iff.mpr fun e he => mem_range.mpr (A.valid e (G.mem_star.mp he).1).1
  have fresh : A.vertex x.val ∉ B := by
    intro h
    obtain ⟨e, he, same⟩ := mem_image.mp h
    obtain ⟨he', hv⟩ := G.mem_star.mp he
    exact (A.valid e he').2 _ hv same
  have unused : z ∉ insert (A.vertex x.val) B := by
    intro h
    obtain ⟨e, he, same⟩ := mem_image.mp ((mem_insert.mp h).resolve_left ne.symm)
    obtain ⟨he', hv⟩ := G.mem_star.mp he
    exact free e he' hv same
  have count := congrArg Finset.card eq
  rw [card_image_of_injective _ Fin.val_injective, card_sdiff_of_subset sub, card_range,
    card_insert_of_notMem unused, card_insert_of_notMem fresh, card_image_iff.mpr (A.proper _)] at count
  have := A.degree_split i x
  omega

/-- It suffices to check vertex omission bounds using exterior degrees,
alongside the shape, walk and column hypotheses. -/
theorem ready_of_deletions [Fintype V] (lists : Theorem24) (r : CoreScale) (i : A.I)
    (degree : ∀ v, q = G.deg v + 2) (hm : G.mu ≤ r.t)
    (deleted : ∀ x, A.Deleted i x)
    (fits : (A.core i).shape.fits (A.core i).graph.support)
    (shores : Palette.properShores (A.core i).shape)
    (large : r.minOrder lists ≤ (A.core i).shape.size)
    (balanced : Palette.balancedColumns (A.core i).palette (A.core i).shape)
    (columns : Palette.columnMissing (A.core i).shape (A.core i).palette (r.tolerance lists))
    (walks : ∀ x y, (A.core i).shape.admissible x y →
      r.b * ((A.core i).shape.size : ℝ) ^ (r.length - 1) ≤
        (A.core i).graph.namedWalkCount r.length x y)
    (rows : ∀ x : ↥(A.core i).vertices, ((G.star A.exterior x.val).card : ℝ) + 2 ≤
      r.tolerance lists * (A.core i).shape.size) :
    (A.core i).Ready lists r := by
  have counts (x) := A.palette_counts i x (degree _) (deleted x)
  refine ⟨(A.core i).mu_le.trans hm, fits, shores, large, fun x => (counts x).1,
    balanced, columns, walks, fun x => ?_⟩
  rw [(counts x).2, Nat.cast_add, Nat.cast_ofNat]
  exact rows x

end CoreAssembly
end MultiTotal
