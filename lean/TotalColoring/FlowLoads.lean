import TotalColoring.FlowLoadsTable
import TotalColoring.FlowTable
import TotalColoring.FlowDirectCounts

/-! Section 7. Sum the loads of the two kinds of transfers under
one law. The first-landing estimate applies to the whole set of
live misses since the ordinary outcome has zero weight off its starts. -/

namespace TotalColoring.Host.Parts

open StoppedWalk Finset Flow
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s m e b l z : ℝ} {d N j r n : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {T : Flow.Table (P.misses G B) n}

theorem misses_bad (c : Fin r) (x) (hx : x ∈ P.misses G B c) : ¬ P.goodAt G B c x :=
  fun ok => ok (mem_filter.mp hx).1 (mem_filter.mp hx).2

theorem misses_few (classes : P.Classes G R Q (P.assignments G Q z) J γ s)
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s) (x : P.Vertex G L d) :
    (Flow.startCount (P.misses G B) x : ℝ) ≤ Restore.allowance d := by
  by_cases live : x ∈ P.liveZone G L d
  · have eq : Flow.startCount (P.misses G B) x = Spread.misses B x := by
      unfold Flow.startCount Spread.misses
      apply congrArg Finset.card
      ext c
      simp [misses, live]
    rw [eq, classes.free_count B early.cover x live]
    exact classes.misses x
  · simp [Flow.startCount, misses, live, Restore.allowance, Real.rpow_nonneg]

namespace WalkInput

variable (h : P.WalkInput G R Q N j γ η)

include h

theorem transfer_visit (early : P.Early G R B (P.tests G Q γ m e b l z) γ s)
    (half : d ≤ 2 * r) (lp : 0 < l) (small : 60 * η ≤ z * γ)
    (law : P.TransferLaw G Q B z l T) (c : Fin r) (v : P.Vertex G L d) :
    T.visitLoad c v ≤
      (6 * 85^4) * (10 / (z * γ * d)) +
      4 * (n : ℝ) * (2 * 85^4 * (d : ℝ)^((1 : ℝ)/3) * (5 / (γ * d))) := by
  have data := h.data early half zero_lt_one le_rfl le_rfl zero_le_one c
  refine T.visit_le c v data (misses_bad (B := B) c) (law.2 c).bound ?_
  rw [law.1]
  exact h.direct_visit (Q := Q) (B := B) (z := z) (q := returnTime m γ e b l)
    early lp half small c v

theorem transfer_insert (classes : P.Classes G R Q (P.assignments G Q z) J γ s)
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s)
    (half : d ≤ 2 * r) (small : 60 * η ≤ z * γ)
    (law : P.TransferLaw G Q B z l T) (u v : P.Vertex G L d) :
    T.insertLoad u v ≤
      2 * Restore.allowance d * (10 / (z * γ * d)) +
      (4 * (5 / (γ * d)) * Restore.allowance d +
        (r : ℝ) * (4 * n * (2 * 85^4 * (d : ℝ)^((1 : ℝ)/3) * (5 / (γ * d))) *
          (5 / (γ * d)))) := by
  have data := h.data early half zero_lt_one le_rfl le_rfl zero_le_one
  have gp := h.gp
  have pn : (0 : ℝ) ≤ 5 / (γ * d) := by positivity
  have few := misses_few (B := B) (m := m) (e := e) (b := b) (l := l) (z := z) classes early
  have direct : (∑ c, (T.direct c u v + T.direct c v u)) ≤
      2 * Restore.allowance d * (10 / (z * γ * d)) := by
    rw [law.1]
    exact h.direct_insert classes early half small u v
  have bound := T.insert_le (F := P.firstStep G B) (ok := P.goodAt G B)
    u v data h.jump_cap pn (misses_bad (B := B)) (fun c => (law.2 c).bound) few direct
  rwa [Fintype.card_fin] at bound

end WalkInput
end TotalColoring.Host.Parts
