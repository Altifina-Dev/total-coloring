import TotalColoring.FlowGhost

/-! A shortcut exchanges membership of the two opposite sides
of every paired core. Auxiliary ends belong to neither side. -/

namespace TotalColoring.Host.Parts

open StoppedWalk Finset Flow Oriented.System
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d r : ℕ}
    (R : P.Rows G L d) (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (B : Oriented.System.Classes (P.unionGraph G J) (Fin r))

theorem ghost_iff {u v} (h : P.Ghost G L d u v) (i : I) :
    u ∈ P.originalPart G L d i ↔ v ∈ P.originalPart G L d (P.opposite i) := by
  rcases h with ⟨hu,hv⟩|⟨k,_,hu,hv⟩
  · exact iff_of_false
      (fun a => P.part_active G L d a ((P.mem_dormant G L d _).mp hu))
      (fun b => P.part_active G L d b ((P.mem_dormant G L d _).mp hv))
  constructor
  · intro a
    rwa [P.originalPart_unique G L d a hu]
  intro b
  have eq := congrArg P.opposite (P.originalPart_unique G L d b hv)
  rw [P.inv,P.inv] at eq
  rwa [eq]

theorem ghost_sign {u v} (h : P.Ghost G L d u v) (i : I) :
    sign (P.originalPart G L d i) (P.originalPart G L d (P.opposite i)) u +
      sign (P.originalPart G L d i) (P.originalPart G L d (P.opposite i)) v = 0 := by
  have eq := P.ghost_iff G h (P.opposite i)
  rw [P.inv] at eq
  simp only [sign,eq,P.ghost_iff G h i]
  ring

theorem jump_sign {u v} (sub : Q ≤ P.host G R) (pos : 0 < P.transition G Q u v)
    (fake : ¬ (P.activeGraph G R).Adj u v) (i : I) :
    sign (P.originalPart G L d i) (P.originalPart G L d (P.opposite i)) u +
      sign (P.originalPart G L d i) (P.originalPart G L d (P.opposite i)) v = 0 :=
  P.ghost_sign G ((P.ghost_jump G Q pos).resolve_left fun e => fake ⟨sub e.1,e.2⟩) i

end
end TotalColoring.Host.Parts
