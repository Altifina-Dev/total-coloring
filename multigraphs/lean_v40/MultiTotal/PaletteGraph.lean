import MultiTotal.Numbers
import Overfull.V64Multigraph

/-! The two representations use the same vertex type and the same edge
names. Passing to the Overfull representation preserves every edge copy. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical

variable {V E : Type} (G : Graph V E)

def toOverfull : Overfull.V64.Multigraph V E where
  ends e := (G.a e, G.b e)
  loopless := G.ne

theorem toOverfull_incident {v : V} {e : E} : G.toOverfull.Incident v e ↔ G.Inc v e := by
  simp [toOverfull, Overfull.V64.Multigraph.Incident, Inc, eq_comm]

variable [Fintype E]

theorem toOverfull_star (v : V) : G.toOverfull.incidentEdges v = G.star univ v := by
  ext e
  simp [G.toOverfull_incident]

theorem toOverfull_degree (v : V) : G.toOverfull.degree v = G.deg v :=
  congrArg Finset.card (G.toOverfull_star v)

theorem toOverfull_parallel (u v : V) : G.toOverfull.parallelEdges u v = G.bundle u v := by
  ext e
  have := G.ne e
  rw [Overfull.V64.Multigraph.parallelEdges, bundle, mem_filter, mem_filter]
  simp only [Overfull.V64.Multigraph.Joins, Inc, toOverfull, Prod.mk.injEq]
  grind

theorem toOverfull_proper {q : ℕ} {f : E → Fin q} :
    G.toOverfull.Proper f ↔ G.Proper univ (fun e => (f e).val) := by
  constructor
  · intro proper v e he e' he' eq
    exact proper (G.toOverfull_incident.mpr (G.mem_star.mp he).2)
      (G.toOverfull_incident.mpr (G.mem_star.mp he').2) (Fin.ext eq)
  · intro proper v e e' he he' eq
    exact proper v (G.mem_star.mpr ⟨mem_univ _, G.toOverfull_incident.mp he⟩)
      (G.mem_star.mpr ⟨mem_univ _, G.toOverfull_incident.mp he'⟩) (congrArg Fin.val eq)

theorem toOverfull_cap [Fintype V] {t : ℕ} (ht : G.mu ≤ t) : G.toOverfull.MultiplicityLE t := by
  intro u v
  rw [Overfull.V64.Multigraph.multiplicity, G.toOverfull_parallel]
  exact (G.bundle_le u v).trans ht

end MultiTotal.Graph
