import TotalColoring.FlowAvoidActive

/-! A chosen transfer visits distinct physical vertices and its color
class has no matching edge crossing out of the visited set. -/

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
    {m e b l z : ℝ} {n : ℕ} {T : Flow.Table (P.misses G B) n}
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s) (half : d ≤ 2*r)
    (law : P.TransferLaw G Q B z l T)

include h early half law

theorem pick_nodup (i : Flow.Index (P.misses G B)) (a : Pick (P.Vertex G L d) n)
    (pos : 0 < T.law.atom i a) : (i.2.val :: Pick.tail a).Nodup := by
  obtain ⟨y, _ | r⟩ := a
  · have ne : i.2.val ≠ y := fun eq => (law.direct_end i y pos).1
      (eq ▸ (mem_filter.mp i.2.property).1)
    simp [Pick.tail, ne]
  exact (h.long_path (law := law) early half i y r pos).2.2.1

theorem pick_closed (i : Flow.Index (P.misses G B)) (a : Pick (P.Vertex G L d) n)
    (pos : 0 < T.law.atom i a) :
    ∀ v ∈ i.2.val :: Pick.tail a,
      ¬P.aux G L d v ∧ ∀ u, B.edge i.1 u v → u ∈ i.2.val :: Pick.tail a := by
  obtain ⟨live, free⟩ := mem_filter.mp i.2.property
  have active := mt (P.mem_dormant G L d i.2.val).mpr (P.live_active G L d live)
  intro v hv
  rcases List.mem_cons.mp hv with eq | hv
  · subst v
    exact ⟨active, fun _ e => (free _ (B.symm e)).elim⟩
  obtain ⟨y, _ | r⟩ := a
  · obtain rfl : v = y := List.mem_singleton.mp hv
    change 0 < T.direct i.1 i.2.val v at pos
    rw [law.1] at pos
    obtain ⟨_, _, edge, _, fy, _⟩ := P.direct_support G Q z B _ pos
    exact ⟨edge.2.2, fun _ e => (fy _ (B.symm e)).elim⟩
  obtain ⟨jump, alt, _, _⟩ := h.long_path (law := law) early half i y r pos
  obtain ⟨ok, all⟩ := h.alternating_closed i.1 alt (h.jump_physical active jump) v hv
  exact ⟨ok, fun u e => List.mem_cons_of_mem _ (all u e)⟩

variable (x : Flow.Index (P.misses G B) → Pick (P.Vertex G L d) n)
    (pos : ∀ i, 0 < T.law.atom i (x i))

include pos

theorem used_physical (c : Fin r) (y) (hy : y ∈ Flow.used x c) : ¬P.aux G L d y := by
  obtain ⟨i, _, hit⟩ := (mem_used x c y).mp hy
  exact (h.pick_closed early half law i (x i) (pos i) y hit).1

theorem used_closed (c : Fin r) (u v) (edge : B.edge c u v) (hv : v ∈ Flow.used x c) :
    u ∈ Flow.used x c := by
  obtain ⟨i, rfl, hit⟩ := (mem_used x c v).mp hv
  exact (mem_used x i.1 u).mpr
    ⟨i, rfl, (h.pick_closed early half law i (x i) (pos i) v hit).2 u edge⟩

end
end TotalColoring.Host.Parts.WalkInput
