import TotalColoring.FlowLoads
import TotalColoring.FlowWaiting
import TotalColoring.WaitingTests
import TotalColoring.KernelSystem

/-! Initial absent colors at all sites tested by the waiting bounds. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset StoppedWalk Oriented.System Flow Extraction Selection
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {m₀ e₀ b₀ l z₀ : ℝ}
    (early : P.Early G R B (P.tests G Q γ m₀ e₀ b₀ l z₀) γ s) (half : d ≤ 2*r)
    {m b e β ε τ₁ τ w₀ θ : ℝ} {n : ℕ} (u : TestScale L γ η ε β m e b N d)
    (realized : P.Realized G R β) (mixed : P.Mixed G d L ε β)
    (z : Timing L γ m e b τ₁ τ n d)
    {X : Finset V} {A : Finset (Finset V)} {K : ℝ}
    (link : (h.system early half u realized mixed z).Link G X A
      (.inl : V ↪ P.Vertex G L d) w₀ θ K)

theorem absent_bound (classes : P.Classes G R Q (P.assignments G Q z₀) J γ s)
    (x) (hx : x ∈ P.liveZone G L d) :
    (((h.system early half u realized mixed z).absent x).card : ℝ) ≤ Restore.allowance d := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (misses_few classes early x)
  intro c hc
  have bad : ¬P.goodAt G B c x := (mem_filter.mp hc).2
  have hit : B.free c x := Classical.byContradiction fun good => bad (fun _ => good)
  simp [misses,hx,hit]

end
end TotalColoring.Host.Parts.WalkInput
