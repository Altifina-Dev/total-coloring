import Conformability.Statements

/-! Theorem 1.2 of the December 13 simple-graph preprint, v66.
The statements in this file are propositions, with no assumption that they hold. -/

namespace TotalColoring

open SimpleGraph

/-- A single degree threshold, independent of order. -/
def LargeDegreeBound : Prop :=
  ∃ D : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    D ≤ G.maxDegree → Nonempty (Conformability.TotalColoring G (G.maxDegree + 2))

/-- The order range outside the earlier Conformability corollary. -/
def SparseRegularBound : Prop :=
  ∃ D : ℕ, ∀ (d n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    D ≤ d → 2 * d + 1 < n → G.IsRegularOfDegree d →
      Nonempty (Conformability.TotalColoring G (d + 2))

/-- The numbering of the vertices is immaterial. -/
theorem on_finite_vertices {D : ℕ}
    (bound : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      D ≤ G.maxDegree → Nonempty (Conformability.TotalColoring G (G.maxDegree + 2)))
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (large : D ≤ G.maxDegree) :
    Nonempty (Conformability.TotalColoring G (G.maxDegree + 2)) := by
  classical
  let e := Fintype.equivFin V
  let H := G.comap e.symm
  let iso : G ≃g H := ⟨e, by simp [H]⟩
  have eq : H.maxDegree = G.maxDegree := iso.maxDegree_eq.symm
  have result := bound _ H (large.trans_eq eq.symm)
  rw [eq] at result
  obtain ⟨C⟩ := result
  exact C.of_occurs ⟨e.toEmbedding, fun {_ _} a => iso.map_rel_iff.mpr a⟩

end TotalColoring
