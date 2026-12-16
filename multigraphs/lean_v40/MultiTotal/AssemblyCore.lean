import MultiTotal.Palette

/-! Section 5.6. A retained graph is carried by subsets of the original
vertex and edge names. Its edge subset need not be induced. For instance,
an edge within one shore of a bipartite core can already be colored. -/

namespace MultiTotal

open Finset Overfull
open scoped Classical

/-- The palette constants for any one type of core are chosen before the host. -/
structure CoreScale where
  t : ℕ
  b : ℝ
  length : ℕ
  mult : 0 < t
  positive : 0 < b
  odd : Odd length
  long : 3 ≤ length

namespace CoreScale

variable (r : CoreScale) (lists : Theorem24)

noncomputable def tolerance : ℝ :=
  (lists r.t r.mult r.b r.positive r.length r.odd r.long).choose

noncomputable def minOrder : ℕ :=
  (lists r.t r.mult r.b r.positive r.length r.odd r.long).choose_spec.2.choose

theorem tolerance_pos : 0 < r.tolerance lists :=
  (lists r.t r.mult r.b r.positive r.length r.odd r.long).choose_spec.1

theorem minOrder_pos : 0 < r.minOrder lists :=
  (lists r.t r.mult r.b r.positive r.length r.odd r.long).choose_spec.2.choose_spec.1

end CoreScale

variable {V E : Type}

structure RetainedCore (G : Graph V E) (q : ℕ) where
  vertices : Finset V
  edges : Finset E
  left : ∀ e ∈ edges, G.a e ∈ vertices
  right : ∀ e ∈ edges, G.b e ∈ vertices
  shape : CoreShape ↥vertices
  palette : ↥vertices → Finset (Fin q)

namespace RetainedCore

variable {G : Graph V E} {q : ℕ} (C : RetainedCore G q)

def graph : Graph ↥C.vertices ↥C.edges where
  a e := ⟨G.a e, C.left _ e.property⟩
  b e := ⟨G.b e, C.right _ e.property⟩
  ne e h := G.ne e (congrArg Subtype.val h)

theorem vertex_of_inc {e : E} (he : e ∈ C.edges) {v : V} (hv : G.Inc v e) :
    v ∈ C.vertices := by
  rcases hv with rfl | rfl
  · exact C.left e he
  · exact C.right e he

theorem inc_iff (v : ↥C.vertices) (e : ↥C.edges) :
    C.graph.Inc v e ↔ G.Inc v.val e.val := by
  simp only [Graph.Inc, graph, Subtype.ext_iff]

/-- These conditions are checked on the retained multigraph itself. Its
order parameter is the larger shore size in the bipartite case. -/
structure Ready (lists : Theorem24) (r : CoreScale) : Prop where
  mult : C.graph.mu ≤ r.t
  fits : C.shape.fits C.graph.support
  shores : Palette.properShores C.shape
  large : r.minOrder lists ≤ C.shape.size
  sizes : ∀ x, (C.palette x).card = C.graph.deg x
  balanced : Palette.balancedColumns C.palette C.shape
  columns : Palette.columnMissing C.shape C.palette (r.tolerance lists)
  walks : ∀ x y, C.shape.admissible x y →
    r.b * (C.shape.size : ℝ) ^ (r.length - 1) ≤ C.graph.namedWalkCount r.length x y
  rows : ∀ x, ((q - (C.palette x).card : ℕ) : ℝ) ≤ r.tolerance lists * C.shape.size

theorem realize (lists : Theorem24) {r : CoreScale} (hq : 0 < q) (h : C.Ready lists r) :
    C.graph.RealizesPalette C.palette :=
  (lists r.t r.mult r.b r.positive r.length r.odd r.long).choose_spec.2.choose_spec.2
    q hq C.graph C.palette C.shape h.mult (by convert h.fits) h.shores h.large h.sizes
    h.balanced h.columns h.walks h.rows

/-- Read the local coloring on the host's edge names. Values off the
retained edge set have no effect on any of the three conclusions. -/
structure Colored (f : E → ℕ) : Prop where
  proper : G.Proper C.edges f
  range : ∀ e ∈ C.edges, f e < q
  exact_colors : ∀ x : ↥C.vertices,
    (G.star C.edges x.val).image f = (C.palette x).image Fin.val

theorem on_host (h : C.graph.RealizesPalette C.palette) : ∃ f : E → ℕ, C.Colored f := by
  obtain ⟨d, proper, hr, colors⟩ := h
  let f (e : E) := if he : e ∈ C.edges then d ⟨e, he⟩ else 0
  have eq (e : E) (he : e ∈ C.edges) : f e = d ⟨e, he⟩ := by simp [f, he]
  have star (x : ↥C.vertices) (e : ↥C.edges) :
      e ∈ C.graph.star univ x ↔ e.val ∈ G.star C.edges x.val := by
    simp [C.inc_iff, e.property]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro v e he e' he' same
    have a := G.mem_star.mp he
    have b := G.mem_star.mp he'
    let x : ↥C.vertices := ⟨v, C.vertex_of_inc a.1 a.2⟩
    rw [eq e a.1, eq e' b.1] at same
    exact congrArg Subtype.val (proper x ((star x ⟨e, a.1⟩).mpr he)
      ((star x ⟨e', b.1⟩).mpr he') same)
  · intro e he
    rw [eq e he]
    exact hr _
  · intro x
    rw [← colors x]
    ext a
    constructor
    · intro ha
      obtain ⟨e, he, rfl⟩ := mem_image.mp ha
      have h := (G.mem_star.mp he).1
      exact mem_image.mpr ⟨⟨e, h⟩, (star x _).mpr he, (eq e h).symm⟩
    · intro ha
      obtain ⟨e, he, rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨e.val, (star x e).mp he, eq _ e.property⟩

end RetainedCore
end MultiTotal
