import TotalColoring.FlowFixed
import TotalColoring.FlowBatch
import TotalColoring.FlowSign

/-! Away from the transfers the old matching kernel still agrees
with the switched classes. Any reserved edge now used by a color
was inserted by the transfers. -/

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

variable (M : Batch (P.activeGraph G R) (P.liveZone G L d) B x)

include M

theorem realized_transfer (classes : P.Classes G R Q (P.assignments G Q z₀) J γ s) :
    let D := h.system early half u realized mixed z
    D.Realization (D.fixed link x) M.switched := by
  let D := h.system early half u realized mixed z
  constructor
  · intro c v y out off pos
    rcases P.ghost_match G B c pos with edge | ⟨step,a,b⟩
    · exact .inl ((M.off out y).mpr edge)
    obtain ⟨p,q,_⟩ := P.ghost_away G R step
    exact .inr ⟨p,q,(M.free_off out).mpr a,(M.free_off off).mpr b⟩
  intro c v y pos
  have full : 0 < P.transition G Q v y := pos.trans_le ((D.kernels c).reduced_le v y)
  rcases P.ghost_jump G Q full with edge | step
  · refine .inr ⟨⟨h.jump.sub edge.1,edge.2⟩,?_⟩
    by_cases mark : (D.fixed link x).insertedAt v y
    · exact .inr mark
    left
    rintro k (⟨a,_⟩|⟨_,i,_,hit⟩)
    · exact classes.unused edge k a
    exact mark ((D.fixed_at link x v y).mpr ⟨i,hit⟩)
  exact .inl (P.ghost_away G R step)

theorem balanced_transfer (i : I) (paired : P.opposite i ≠ i) :
    let D := h.system early half u realized mixed z
    BalancedSteps D (D.fixed link x) M.switched
      (P.originalPart G L d i) (P.originalPart G L d (P.opposite i)) := by
  let D := h.system early half u realized mixed z
  constructor
  · exact disjoint_left.mpr fun y live =>
      P.liveZone_outside G L d y live _ (P.originalCore_mem G L d i paired)
  · intro c v y step blank out _
    rcases P.ghost_match G B c step with edge | ⟨ghost,_⟩
    · exact (blank ((M.off out y).mpr edge)).elim
    exact P.ghost_sign G ghost i
  · intro c v y step fake
    exact P.jump_sign G R Q h.jump.sub (step.trans_le ((D.kernels c).reduced_le v y)) fake i

end
end TotalColoring.Host.Parts.WalkInput
