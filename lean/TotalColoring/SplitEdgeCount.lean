import TotalColoring.SplitSubgraph
import TotalColoring.SplitSupport

/-! Identify the signed deviation on an oriented copy with the
difference of the ordinary internal edge counts. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

def edges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  (G.induce (S : Set V)).edgeFinset.card

omit [DecidableEq V] in
private theorem eq_edges {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G = H) (S : Finset V) : edges G S = edges H S := by
  subst H
  congr 1

variable {G : SimpleGraph V} [DecidableRel G.Adj] {A U : Finset (V × V)} (h : Orients G A)
include h

theorem Orients.edge_mass (S : Finset V) : Split.edges G S = mass A (within S) := by
  have eq : G = graphOf G A := by
    ext x y
    rw [h.graphOf_adj (Subset.refl _), h.edges]
  rw [eq_edges eq S, mass_internal, Split.edges, h.graphOf_internal (Subset.refl _)]

theorem Orients.deviation_eq (sub : U ⊆ A) (S : Finset V) :
    Split.edges (graphOf G U) S - Split.edges G S / 2 = deviation A U (within S) := by
  rw [deviation, h.edge_mass, mass_internal, mass_internal, Split.edges, h.graphOf_internal sub]

variable [Fintype V] {k : ℕ}

theorem Orients.even_halves (reg : G.IsRegularOfDegree k) (four : 4 ∣ k) :
    (∀ x, Even (outgoing A x).card) ∧ (∀ x, Even (incoming A x).card) := by
  have both (x) : 2 * (outgoing A x).card = k := by
    have := (h.degrees x).trans (reg x)
    have := h.balance x
    omega
  constructor
  · intro x
    rw [Nat.even_iff]
    have := both x
    omega
  · intro x
    rw [← h.balance, Nat.even_iff]
    have := both x
    omega

end
end TotalColoring.Split
