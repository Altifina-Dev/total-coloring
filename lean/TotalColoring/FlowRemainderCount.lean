import TotalColoring.FlowGhost

/-! At a physical vertex the degree lost when stripping a graph is the
number of neighbors in the auxiliary set. In a paired part a positive
fraction of the initial degree is reserved on those auxiliary edges. -/

namespace TotalColoring.Host.Parts

open Finset Round Restore
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    (R : P.Rows G L d) (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]

theorem strip_row (x : P.Vertex G L d) (hx : ¬P.aux G L d x) :
    ((P.strip G L d Q).degree x : ℝ) +
      (Q.neighborFinset x ∩ P.dormant G L d).card = Q.degree x := by
  have eq : (P.strip G L d Q).neighborFinset x =
      Q.neighborFinset x \ P.dormant G L d := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, P.strip_adj, mem_sdiff, hx,
      not_false_eq_true, true_and, P.mem_dormant]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, ← Nat.cast_add,
    card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]

theorem selected_degree (J : Fin r → SimpleGraph (P.Vertex G L d)) (x) :
    (P.strip G L d (selected J)).degree x = (P.unionGraph G J).degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext y
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨⟨c, edge⟩, nx, ny⟩
    exact ⟨c, edge, nx, ny⟩
  · rintro ⟨c, edge, nx, ny⟩
    exact ⟨⟨c, edge⟩, nx, ny⟩

variable {P G R Q} (h : P.WalkInput G R Q N j γ η)

include h

theorem WalkInput.reserve_aux (i : I) (paired : P.opposite i ≠ i)
    (x : P.Vertex G L d) (hx : x ∈ P.originalPart G L d i) :
    γ*d/5 ≤ ((Q.neighborFinset x ∩ P.dormant G L d).card : ℝ) := by
  have cut := P.strip_row G Q x (P.part_active G L d hx)
  have degree := (h.jump.degree x).1
  rw [h.share_eq] at degree
  have mass := P.jump_paired G R Q h.jump h.share_eq h.big h.reg h.bounds i paired x hx
  have limits := P.jump_bounds G R Q h.jump h.share_eq h.eighty x
  have pos : 0 < (Q.maxDegree:ℝ) := by linarith only [h.big, limits.1]
  rw [P.jump_degree, div_le_iff₀ pos] at mass
  linarith only [degree, cut, mass, limits.2.2, h.big]

end
end TotalColoring.Host.Parts
