import TotalColoring.Reconcile

/-! Theorem 1.2 of the simple-graph preprint, v66.
The degree threshold is chosen before the graph and its order. -/

namespace TotalColoring

open SimpleGraph

universe u

theorem large_degree_bound : LargeDegreeBound :=
  bound_of_exterior exterior_coloring

/-- Every finite simple graph of sufficiently large maximum degree d
admits a total coloring with d + 2 colors. -/
theorem theorem_1_2 :
    ∃ D : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      D ≤ G.maxDegree → Nonempty (Conformability.TotalColoring G (G.maxDegree + 2)) := by
  obtain ⟨D, bound⟩ := large_degree_bound
  refine ⟨D, ?_⟩
  intro V _ G _ large
  exact on_finite_vertices bound G large

/-- The same theorem with the proper vertex and edge colorings and their
incidence condition displayed separately. -/
theorem total_coloring :
    ∃ D : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      D ≤ G.maxDegree →
      ∃ (vertex : G.Coloring (Fin (G.maxDegree + 2)))
        (edge : G.lineGraph.Coloring (Fin (G.maxDegree + 2))),
        ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → vertex v ≠ edge e := by
  obtain ⟨D, bound⟩ := theorem_1_2.{u}
  refine ⟨D, ?_⟩
  intro V _ G _ large
  obtain ⟨C⟩ := bound G large
  exact ⟨C.vertex, C.edge, C.compatible⟩

end TotalColoring
