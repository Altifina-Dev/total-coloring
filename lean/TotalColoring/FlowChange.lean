import TotalColoring.FlowSigned
import TotalColoring.FlowOld
import TotalColoring.FlowCoreTotal

/-! The two core error bounds after all transfers have been made. -/

namespace TotalColoring.Host.Parts

open StoppedWalk Finset Flow Oriented.System
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s m e b l z : ℝ} {d N j r n : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {T : Flow.Table (P.misses G B) n}
    (law : P.TransferLaw G Q B z l T)

variable (h : P.WalkInput G R Q N j γ η)
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s) (half : d ≤ 2*r)
    (x : Flow.Index (P.misses G B) → Pick (P.Vertex G L d) n)
    (pos : ∀ i, 0 < T.law.atom i (x i))

include h early half law pos

theorem WalkInput.change_signed {κ : ℝ} (terminal : P.TerminalCounts G κ x)
    (M : Batch (P.activeGraph G R) (P.liveZone G L d) B x) (i : I) (paired : P.opposite i ≠ i) :
    let U := P.originalPart G L d i
    let W := P.originalPart G L d (P.opposite i)
    (∀ c, |M.switched.discrepancy U W c - B.discrepancy U W c| ≤
      (10 + 6 * 85^4) * ⌈P.width i / d⌉₊) ∧
    (∑ c, |M.switched.discrepancy U W c - B.discrepancy U W c|) ≤ κ * P.width i := by
  intro U W
  have old := h.old_signed (law := law) early half x pos i paired
  have shortcut (a u v) (step : moves x a u v) (fake : ¬ (P.activeGraph G R).Adj u v) :
      sign U W u + sign U W v = 0 :=
    P.jump_sign G R Q h.jump.sub (h.pick_jump (law := law) early half a _ (pos a) step) fake i
  obtain ⟨single,total⟩ := terminal i paired
  exact ⟨fun c => (M.discrepancy_one U W old shortcut c).trans (single c),
    (M.discrepancy_total U W old shortcut).trans total⟩

end
end TotalColoring.Host.Parts
