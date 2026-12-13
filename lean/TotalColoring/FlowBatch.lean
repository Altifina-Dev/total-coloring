import TotalColoring.FlowAvoidUsed
import TotalColoring.FlowFree
import TotalColoring.FlowGhost
import TotalColoring.FlowJoint

/-! The transfer law and pair exclusions give a physical switch.
Only edges of the reserved factor are inserted. -/

namespace TotalColoring.Host.Parts

open StoppedWalk Finset Flow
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
    (classes : P.Classes G R Q (P.assignments G Q z) J γ s)
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s) (half : d ≤ 2*r)
    (x : Flow.Index (P.misses G B) → Pick (P.Vertex G L d) n)
    (pos : ∀ i, 0 < T.law.atom i (x i))

include classes

theorem Classes.union_sub : P.unionGraph G J ≤ P.activeGraph G R := by
  rintro u v ⟨c,edge⟩
  exact ⟨classes.strip_host c edge,edge.2⟩

theorem Classes.unused {u v} (edge : (P.strip G L d Q).Adj u v) (c : Fin r) :
    ¬B.edge c u v := by
  intro hit
  obtain ⟨a,ha⟩ := B.sub hit
  exact SimpleGraph.disjoint_left.mp (classes.avoid a) u v edge.1 ha.1

include law h early half pos

theorem WalkInput.batch {near : P.Vertex G L d → P.Vertex G L d → Prop}
    (safe : ∀ i j, i ≠ j → ¬conflict (P.liveZone G L d) near i (x i) j (x j)) :
    Batch (P.activeGraph G R) (P.liveZone G L d) B x := by
  refine ⟨classes.union_sub,fun i => h.pick_nodup early half law i _ (pos i), ?_,
    fun a b => jumps_same safe a b,h.used_closed early half law x pos,?_,
    fun _ _ live miss => mem_filter.mpr ⟨live,miss⟩,fun i => law.off i _ (pos i)⟩
  · intro i j same u left right
    exact by_contra fun ne => safe i j ne (.inl ⟨same,u,left,right⟩)
  · intro i u v step
    have jump := h.pick_jump (law := law) early half i _ (pos i) step
    rcases P.ghost_jump G Q jump with edge|fake
    · exact .inl ⟨⟨h.jump.sub edge.1,edge.2⟩,classes.unused edge⟩
    exact .inr (P.ghost_away G R fake)

end
end TotalColoring.Host.Parts
