import MultiTotal.Density
import TotalColoring.EdmondsRestrict

/-! The Edmonds construction in v66 uses named edges, so different parallel
edges already have separate coordinates. Identify its cuts and matchings
with those of the multigraph. -/

namespace MultiTotal.Graph

open Finset TotalColoring
open scoped Classical

variable {V E : Type} [Fintype E] [DecidableEq V] (G : Graph V E)

theorem edmonds_cross (S : Finset V) :
    Edmonds.cross G.a G.b S = G.boundary S := by
  ext e
  simp [boundary]

theorem edmonds_unit (x : V) :
    Edmonds.cross G.a G.b {x} = G.star univ x := by
  ext e
  have := G.ne e
  simp only [Edmonds.mem_cross, mem_singleton, G.mem_star, mem_univ, true_and, Inc]
  grind

variable [DecidableEq E]

theorem edmonds_star (M : Finset E) (x : V) :
    M ∩ Edmonds.cross G.a G.b {x} = G.star M x := by
  rw [G.edmonds_unit]
  ext e
  simp

theorem edmonds_matching (M : Finset E) :
    Edmonds.Matching G.a G.b M ↔ G.Matching M := by
  simp only [Edmonds.Matching, Matching, G.edmonds_star]

theorem edmonds_miss (M : Finset E) (x : V) :
    Edmonds.Miss G.a G.b M x ↔ G.star M x = ∅ := by
  rw [Edmonds.Miss, G.edmonds_star]

/-- Collect the mass of all outcomes with the same matching. The marginals
on edge names and the probabilities of vertex misses are unchanged. -/
theorem uniform_to_marginals {a b : ℝ} (h : Edmonds.Uniform G.a G.b a b) :
    ∃ p : Finset E → ℝ, Edmonds.Marginals (fun _ => a) p ∧
      (∀ M, 0 < p M → G.Matching M) ∧
      ∀ x, (∑ M, if G.star M x = ∅ then p M else 0) = b := by
  obtain ⟨Ω, inst, w, f, nn, mass, matching, edge, miss⟩ := h
  let p (M : Finset E) := ∑ i with f i = M, w i
  have agg (P : Finset E → Prop) [DecidablePred P] :
      (∑ M, if P M then p M else 0) = ∑ i, if P (f i) then w i else 0 := by
    have term (M : Finset E) : p M = ∑ i, if f i = M then w i else 0 := sum_filter _ _
    simp_rw [term]
    rw [← sum_filter, sum_comm]
    simp
  refine ⟨p, ⟨fun M => sum_nonneg fun i _ => nn i, (sum_fiberwise univ f w).trans mass, ?_⟩,
    ?_, ?_⟩
  · intro e
    exact (agg (fun M => e ∈ M)).trans (edge e)
  · intro M hM
    obtain ⟨i, hi, pos⟩ := (sum_pos_iff_of_nonneg (s := univ.filter fun i => f i = M)
      (fun i _ => nn i)).mp hM
    rw [← (mem_filter.mp hi).2]
    exact (G.edmonds_matching _).mp (matching i pos)
  · intro x
    refine (agg (fun M => G.star M x = ∅)).trans ?_
    simpa only [G.edmonds_miss] using miss x

end MultiTotal.Graph
