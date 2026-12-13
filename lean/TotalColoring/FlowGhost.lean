import TotalColoring.FlowPositive
import TotalColoring.SwitchBalance

/-! Classify the nonphysical steps of the two kernels and show
that they change no signed part count. -/

namespace TotalColoring.Host.Parts

open StoppedWalk Finset Flow Oriented.System
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d r : ℕ}
    (R : P.Rows G L d) (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (B : Oriented.System.Classes (P.unionGraph G J) (Fin r))

abbrev activeGraph := P.strip G L d (P.host G R)

def Ghost (L : ℝ) (d : ℕ) (u v : P.Vertex G L d) :=
  (u ∈ P.dormant G L d ∧ v ∈ P.dormant G L d) ∨
    ∃ i, P.opposite i ≠ i ∧ u ∈ P.originalPart G L d i ∧
      v ∈ P.originalPart G L d (P.opposite i)

theorem ghost_away {u v} (h : P.Ghost G L d u v) :
    u ∉ P.liveZone G L d ∧ v ∉ P.liveZone G L d ∧ ¬(P.activeGraph G R).Adj u v := by
  rcases h with ⟨hu,hv⟩|⟨i,paired,hu,hv⟩
  · exact ⟨fun a => P.live_active G L d a hu,fun b => P.live_active G L d b hv,
      fun e => e.2.1 ((P.mem_dormant G L d _).mp hu)⟩
  have hc := P.originalCore_mem G L d i paired
  refine ⟨fun a => P.liveZone_outside G L d u a _ hc (mem_union_left _ hu),
    fun b => P.liveZone_outside G L d v b _ hc (mem_union_right _ hv),?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
  exact fun e => ((P.original_part G R hx y).mp e.1).2 hy

theorem ghost_jump {u v} (h : 0 < P.transition G Q u v) :
    (P.strip G L d Q).Adj u v ∨ P.Ghost G L d u v := by
  by_cases live : (P.strip G L d Q).Adj u v
  · exact .inl live
  have zero := le_of_not_gt (mt (P.jump_positive G Q u v).mp live)
  rw [transition, extraJump, Matrix.add_apply, Matrix.add_apply] at h
  by_cases high : 0 < idle (P.dormant G L d) u v
  · obtain ⟨a,b,_⟩ := idle_hit _ high
    exact .inr (.inl ⟨a,b⟩)
  exact .inr (.inr (P.jumpShortcut_pos G _ (by linarith only [zero,h,le_of_not_gt high])))

theorem ghost_match (c : Fin r) {u v} (h : 0 < P.firstStep G B c u v) :
    B.edge c u v ∨ (P.Ghost G L d u v ∧ B.free c u ∧ B.free c v) := by
  rw [firstStep, Matrix.add_apply] at h
  by_cases high : 0 < idle (P.dormant G L d) u v
  · obtain ⟨a,b,_⟩ := idle_hit _ high
    refine .inr ⟨.inl ⟨a,b⟩,?_,?_⟩
    · intro y edge
      obtain ⟨k,hk⟩ := B.sub edge
      exact hk.2.1 ((P.mem_dormant G L d _).mp a)
    · intro y edge
      obtain ⟨k,hk⟩ := B.sub edge
      exact hk.2.1 ((P.mem_dormant G L d _).mp b)
  obtain edge|⟨i,p,hu,hv,fu,fv⟩ :=
    P.matching_pos G B c (x := u) (y := v) (by linarith only [h,le_of_not_gt high])
  · exact .inl edge
  exact .inr ⟨.inr ⟨i,p,hu,hv⟩,fu,fv⟩

end
end TotalColoring.Host.Parts
