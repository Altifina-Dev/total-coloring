import Conformability.Statements

/-!
## Reduction to connected regular graphs

A component contains every edge incident to any of its vertices. Thus it
preserves the vertex degrees, and the same palette can be reused independently
in all components. Two conflicting objects always lie in one component.
-/

namespace TotalColoring

open SimpleGraph

/-- Combine total colorings of the components using the same palette. -/
theorem totalColoring_of_components {V : Type} (G : SimpleGraph V) {k : ℕ}
    (color : ∀ C : G.ConnectedComponent, Nonempty (Conformability.TotalColoring C.toSimpleGraph k)) :
    Nonempty (Conformability.TotalColoring G k) := by
  classical
  let P := fun C => (color C).some
  let vertex : V → Fin k := fun x => (P (G.connectedComponentMk x)).vertex ⟨x, rfl⟩
  have vertex_eq (C : G.ConnectedComponent) (x : V) (hx : x ∈ C.supp) :
      vertex x = (P C).vertex ⟨x, hx⟩ := by
    change G.connectedComponentMk x = C at hx
    subst C
    rfl
  -- Record an edge of a component together with its image in the original graph.
  have local_edge (e : G.edgeSet) : ∃ i : Fin k, ∃ (C : G.ConnectedComponent)
      (f : C.toSimpleGraph.edgeSet), f.val.map Subtype.val = e.val ∧ i = (P C).edge f := by
    rcases e with ⟨⟨x, y⟩, h⟩
    let C := G.connectedComponentMk x
    have hy : y ∈ C.supp := C.mem_supp_of_adj_mem_supp (show x ∈ C.supp from rfl) h
    let f : C.toSimpleGraph.edgeSet := ⟨s(⟨x, rfl⟩, ⟨y, hy⟩), h⟩
    exact ⟨(P C).edge f, C, f, rfl, rfl⟩
  choose edge he using local_edge
  -- At either endpoint the edge color comes from that endpoint's component.
  have edge_at (e : G.edgeSet) (x : V) (hx : x ∈ e.val) :
      ∃ f : (G.connectedComponentMk x).toSimpleGraph.edgeSet, ⟨x, rfl⟩ ∈ f.val ∧
        f.val.map Subtype.val = e.val ∧ edge e = (P (G.connectedComponentMk x)).edge f := by
    obtain ⟨C, f, hmap, hi⟩ := he e
    rw [← hmap] at hx
    obtain ⟨⟨y, hy⟩, hmem, rfl⟩ := Sym2.mem_map.mp hx
    change G.connectedComponentMk y = C at hy
    subst C
    exact ⟨f, hmem, hmap, hi⟩
  refine ⟨⟨Coloring.mk vertex ?_, Coloring.mk edge ?_, ?_⟩⟩
  · intro x y h
    let C := G.connectedComponentMk x
    have hy := C.mem_supp_of_adj_mem_supp (show x ∈ C.supp from rfl) h
    rw [vertex_eq C x rfl, vertex_eq C y hy]
    exact (P C).vertex.valid h
  · intro e f hef
    obtain ⟨hne, x, hx, hy⟩ := lineGraph_adj_iff_exists.mp hef
    obtain ⟨a, ha, ma, ia⟩ := edge_at e x hx
    obtain ⟨b, hb, mb, ib⟩ := edge_at f x hy
    rw [ia, ib]
    apply (P (G.connectedComponentMk x)).edge.valid
    refine lineGraph_adj_iff_exists.mpr ⟨?_, ⟨x, rfl⟩, ha, hb⟩
    intro eq
    subst b
    exact hne (Subtype.ext (ma.symm.trans mb))
  · intro e x hx
    change vertex x ≠ edge e
    obtain ⟨f, hf, _, hi⟩ := edge_at e x hx
    rw [hi]
    exact (P (G.connectedComponentMk x)).compatible f ⟨x, rfl⟩ hf

/-- To color a finite regular graph, it suffices to color connected regular
graphs of the same degree and at most its order. -/
theorem totalColoring_of_connected_regular {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (connected : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → H.IsRegularOfDegree d → Fintype.card W ≤ Fintype.card V →
        Nonempty (Conformability.TotalColoring H (d + 2))) :
    Nonempty (Conformability.TotalColoring G (d + 2)) := by
  classical
  apply totalColoring_of_components
  intro C
  apply connected C C.toSimpleGraph C.connected_toSimpleGraph
  · intro x
    let e : C.toSimpleGraph.neighborSet x ≃ G.neighborSet x.val :=
      { toFun := fun y => ⟨y.val.val, y.property⟩
        invFun := fun y => ⟨⟨y.val, C.mem_supp_of_adj_mem_supp x.property y.property⟩, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← hG x.val, ← C.toSimpleGraph.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
    exact Fintype.card_congr e
  · exact Fintype.card_le_of_injective (fun x : C => x.val) Subtype.val_injective

end TotalColoring
