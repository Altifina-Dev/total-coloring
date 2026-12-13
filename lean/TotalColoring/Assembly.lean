import TotalColoring.Components
import TotalColoring.CoresBounds

/-! Conditional assembly of Theorem 1.2. The construction required in
Sections 4–11 is deliberately visible as a hypothesis. -/

namespace TotalColoring

open SimpleGraph

/-- The outstanding construction. All degree thresholds and the type cap
are uniform in the order. The partial coloring must already assign every
vertex and all edges outside the retained graphs. -/
def BoundaryConstruction : Prop :=
  ∃ (a : CoreAllowances) (L : ℝ) (J D : ℕ),
    ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      D ≤ d → 2 * d + 1 < Fintype.card V → G.Connected → G.IsRegularOfDegree d →
      Nonempty (BoundaryData G d a L J)

/-- Combine the order-independent estimates and the connected reduction. -/
theorem bound_of_boundary_construction (build : BoundaryConstruction) : LargeDegreeBound := by
  obtain ⟨a, L, J, D, build⟩ := build
  obtain ⟨K, finish⟩ := totalColoring_of_core_bounds.{0} a L J
  refine bound_iff_connected_regular.mpr ⟨max D K, ?_⟩
  intro d V _ G _ large sparse conn reg
  obtain ⟨before, after⟩ := max_le_iff.mp large
  obtain ⟨B⟩ := build d V G before sparse conn reg
  exact finish G d after B

/-- Spelled out on any finite vertex type, still conditional on the construction. -/
theorem finite_bound_of_boundary_construction (build : BoundaryConstruction) :
    ∃ D : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      D ≤ G.maxDegree →
      ∃ (vertex : G.Coloring (Fin (G.maxDegree + 2)))
        (edge : G.lineGraph.Coloring (Fin (G.maxDegree + 2))),
        ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → vertex v ≠ edge e := by
  obtain ⟨D, bound⟩ := bound_of_boundary_construction build
  refine ⟨D, ?_⟩
  intro V _ G _ large
  obtain ⟨C⟩ := on_finite_vertices bound G large
  exact ⟨C.vertex, C.edge, C.compatible⟩

end TotalColoring
