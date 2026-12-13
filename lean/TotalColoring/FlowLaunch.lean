import TotalColoring.FlowCoreTotal
import TotalColoring.FlowJoint
import TotalColoring.FlowWatchHost
import TotalColoring.FlowSupport
import TotalColoring.FlowScale

/-! Simultaneous selection on the concrete host. After the early
matchings and the jump factor have been chosen, the only tests
supplied from outside are the contact weights. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset StoppedWalk Oriented.System Flow
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {m₀ e₀ b₀ l z₀ : ℝ} {n₀ : ℕ} {T : Flow.Table (P.misses G B) n₀}
    (early : P.Early G R B (P.tests G Q γ m₀ e₀ b₀ l z₀) γ s) (half : d ≤ 2*r)
    {m b e β ε τ₁ τ w₀ θ : ℝ} {n : ℕ} (u : TestScale L γ η ε β m e b N d)
    (realized : P.Realized G R β) (mixed : P.Mixed G d L ε β)
    (z : Timing L γ m e b τ₁ τ n d)
    {X : Finset V} {A : Finset (Finset V)} {K : ℝ}
    (link : (h.system early half u realized mixed z).Link G X A
      (.inl : V ↪ P.Vertex G L d) w₀ θ K)
    (law : P.TransferLaw G Q B z₀ l T)
    (x : Flow.Index (P.misses G B) → Pick (P.Vertex G L d) n₀)

variable {κ ν a : ℝ} {k q t : ℕ}

include law

theorem launch {P₀ : Type} [Fintype P₀] (classes : P.Classes G R Q (P.assignments G Q z₀) J γ s)
    (rd : r ≤ d) (lp : 0 < l) (hn : 0 < n₀) (small : 60 * η ≤ z₀ * γ)
    (tiny : 64 * η ≤ κ * z₀) (reserve : Restore.allowance d ≤ κ * d / 8)
    (big : 40 ≤ κ * d) (visit : VisitBudget L γ z₀ n₀ d k)
    (ht : 0 ≤ τ) (low : 1024*(6*85^4)/l ≤ 1/100) (little : 100*(1024*(6*85^4)/l) ≤ κ)
    (inc : (1/2:ℝ)^q * d ≤ 1/128)
    (guard : 32 * (3 * (d:ℝ) / 5 * (1024*(6*85^4)/l)) + 2*q + 6 ≤ (d:ℝ) / 5 * τ)
    (f : P₀ → P.Vertex G L d → ℝ) (pos : 0 < θ)
    (nn : ∀ s y, 0 ≤ f s y) (mass : ∀ s, ∑ y ∈ P.liveZone G L d, f s y ≤ a*d)
    (rows : ∀ y, ∑ s, f s y ≤ 1) (bound : ∀ s y, f s y ≤ θ)
    (fee : (1/2:ℝ)^t * (1/θ) ≤ 1/128)
    (room : 32 * (a * (1024*(6*85^4)/l) / θ) + 2*t + 6 ≤ ν / θ) :
    let D := h.system early half u realized mixed z
    ∃ x, (∀ i, 0 < T.law.atom i (x i)) ∧ D.SafeTransfers link x ∧
      WatchBound (P.misses G B) x (P.visitSets G R) k ∧ P.TerminalCounts G κ x ∧
      Light (P.liveZone G L d) x f ν ∧ D.Guard link x := by
  let D := h.system early half u realized mixed z
  have high : d ≤ 2 * Fintype.card (Fin r) := by simpa using half
  have card : Fintype.card (Fin r) ≤ d := by simpa using rd
  have ta : 0 ≤ 1024*(6*85^4)/l := by positivity
  have watch := h.transfer_watch realized classes early half rd hn lp small law visit
  have cores := h.ordinary_counts T law.columns card ta (by linarith only [low]) little big
  obtain ⟨p,q,vn,jn,visits,jumps,cost⟩ := h.transfer_loads classes early half rd lp small law visit
  obtain ⟨x,positive,safe,⟨seen,core⟩,rest⟩ := D.joint_transfers link T ht high card ta law.columns hn
    vn jn (h.clean_tail (law := law) early half) law.off visits jumps cost low inc guard
    f pos nn mass rows bound fee room watch cores
  exact ⟨x,positive,safe,seen,h.terminal_counts law classes early lp visit.zp tiny reserve
    positive core,rest⟩

end
end TotalColoring.Host.Parts.WalkInput
