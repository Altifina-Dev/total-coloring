import TotalColoring.FlowEnergyScale
import TotalColoring.ReturnBegin

/-! Every subset of nonexceptional live misses has a spread
endpoint distribution under the averaged walk, before deletions. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset Matrix StoppedWalk
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s m e b l z : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    (h : P.WalkInput G R Q N j γ η)
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s) (lp : 0 < l)
    (c : Fin r) (X : Finset (P.Vertex G L d))
    (sub : X ⊆ (P.liveZone G L d).filter (B.free c))
    (plain : ∀ x ∈ X, P.exception G Q z x = none)

include h early lp sub plain

theorem flow_energy :
    normSq ((pairAverage (P.transition G Q) (P.firstStep G B c)
      (flowLength γ l (returnTime m γ e b l)))ᵀ *ᵥ fun y => if y ∈ X then 1 else 0) ≤
      4 * ((6 * 85^4) * X.card / (l * d)) := by
  have qp := lt_of_lt_of_le (by decide : 0 < 2) (returnTime_two m γ e b l)
  exact h.jump_law.flow_energy (h.first_law (B := B) c) h.ready.pos h.gp lp qp
    early.spread c X sub plain

theorem flow_energy_sum :
    ∑ y, (∑ x ∈ X, pairAverage (P.transition G Q) (P.firstStep G B c)
      (flowLength γ l (returnTime m γ e b l)) x y) ^ 2 ≤
      4 * ((6 * 85^4) * X.card / (l * d)) := by
  rw [← endpoint_norm]
  exact h.flow_energy early lp c X sub plain

end TotalColoring.Host.Parts.WalkInput
