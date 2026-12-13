import TotalColoring.FlowLoadsPick
import TotalColoring.FlowTable
import TotalColoring.FlowLong

/-! The transfer endpoint bound applies to the whole table, since
every ordinary entry off the nonexceptional starting set is zero. -/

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

include law

theorem TransferLaw.columns :
    T.EndCap (1024*(6*85^4)/l / d) := by
  intro c y
  have sub : P.starts G Q B z c ⊆ P.misses G B c := filter_subset _ _
  rw [← sum_subset sub (fun x _ hx => sum_eq_zero fun r _ => (law.2 c).off x hx y r),
    div_div]
  exact (law.2 c).col y

theorem TransferLaw.direct_end (i : Flow.Index (P.misses G B)) (y)
    (pos : 0 < T.law.atom i (y,none)) :
    y ∉ P.liveZone G L d ∧ B.free i.1 y := by
  change 0 < T.direct i.1 i.2.val y at pos
  rw [law.1] at pos
  obtain ⟨_,_,_,out,free,_⟩ := P.direct_support G Q z B _ pos
  exact ⟨out,free⟩

theorem TransferLaw.off (i : Flow.Index (P.misses G B)) (a : Pick (P.Vertex G L d) n)
    (pos : 0 < T.law.atom i a) (none : a.2 = Option.none) :
    a.1 ∉ P.liveZone G L d := by
  obtain ⟨y,_ | r⟩ := a
  · exact (law.direct_end i y pos).1
  cases none

variable (h : P.WalkInput G R Q N j γ η)
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s) (half : d ≤ 2*r)

include h early half

theorem WalkInput.long_path (i : Flow.Index (P.misses G B)) (y) (a : PairRoute (P.Vertex G L d) n)
    (pos : 0 < T.law.atom i (y,some a)) :
    0 < P.transition G Q i.2.val a.2.1 ∧
      Alternates (P.firstStep G B i.1) (P.transition G Q) a.2.1 y
        (vertices a.1.val a.2.1 y a.2.2) ∧
      (pairVertices i.2.val y a).Nodup ∧
      ∀ v ∈ vertices a.1.val a.2.1 y a.2.2, P.goodAt G B i.1 v := by
  have data := h.data early half zero_lt_one le_rfl le_rfl zero_le_one i.1
  have w := pos.trans_le ((law.2 i.1).bound i.2.val y a)
  exact data.pair_valid (P.first_diag G B _) (WalkInput.first_zero _) i.2.val y a
    (pos_of_mul_pos_right w (by norm_num))

theorem WalkInput.clean_tail (i : Flow.Index (P.misses G B)) (a : Pick (P.Vertex G L d) n)
    (pos : 0 < T.law.atom i a) :
    ∀ v ∈ Pick.tail a, v ∉ P.misses G B i.1 := by
  obtain ⟨y,_ | r⟩ := a
  · intro v hv miss
    have e : v = y := List.mem_singleton.mp hv
    subst v
    exact (law.direct_end i y pos).1 (mem_filter.mp miss).1
  intro v hv miss
  obtain ⟨live,free⟩ := mem_filter.mp miss
  exact (h.long_path (law := law) early half i y r pos).2.2.2 v hv live free

end
end TotalColoring.Host.Parts
