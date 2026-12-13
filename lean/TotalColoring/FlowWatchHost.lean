import TotalColoring.FlowWatch
import TotalColoring.FlowWatchBudget
import TotalColoring.FlowWatchSizes

/-! Section 7, visited vertices and the first two partner costs on the
physical host. The same threshold works for all choices of the table. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset Flow Restore
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L β γ η s m e b l z : ℝ} {d N j r n k : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {T : Flow.Table (P.misses G B) n}
    (h : P.WalkInput G R Q N j γ η)

include h

theorem transfer_loads (classes : P.Classes G R Q (P.assignments G Q z) J γ s)
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s)
    (half : d ≤ 2 * r) (rd : r ≤ d) (lp : 0 < l) (small : 60 * η ≤ z * γ)
    (law : P.TransferLaw G Q B z l T) (budget : VisitBudget L γ z n d k) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ (∀ c v, T.visitLoad c v ≤ p) ∧
      (∀ x y, T.insertLoad x y ≤ q) ∧ 2*n*p + n*q ≤ 1/100 := by
  have vn := visitFactor_nn h.gp budget.zp n
  have jn := insertFactor_nn h.gp budget.zp n
  have dn : 0 ≤ allowance d := by unfold allowance; positivity
  refine ⟨visitRate γ z n d, insertRate γ z n d, ?_, ?_, ?_, ?_, budget.conflict⟩
  · unfold visitRate
    positivity
  · unfold insertRate
    positivity
  · exact fun c v => (h.transfer_visit early half lp small law c v).trans
      (visit_le_scale h.gp budget.zp budget.one n)
  · exact fun x y => (h.transfer_insert classes early half small law x y).trans
      (insert_le_scale h.gp budget.zp budget.one rd n)

theorem transfer_watch (real : P.Realized G R β)
    (classes : P.Classes G R Q (P.assignments G Q z) J γ s)
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s)
    (half : d ≤ 2 * r) (rd : r ≤ d) (hn : 0 < n) (lp : 0 < l)
    (small : 60 * η ≤ z * γ) (law : P.TransferLaw G Q B z l T)
    (budget : VisitBudget L γ z n d k) :
    Counts T.law (1/128) (fun x => WatchBound (P.misses G B) x (P.visitSets G R) k) := by
  have nonneg : 0 ≤ visitRate γ z n d := by
    have vn := visitFactor_nn h.gp budget.zp n
    unfold visitRate allowance
    positivity
  have visits (c v) : T.visitLoad c v ≤ visitRate γ z n d :=
    (h.transfer_visit early half lp small law c v).trans
      (visit_le_scale h.gp budget.zp budget.one n)
  refine T.watch_counts (P.visitSets G R) hn budget.pos visits
    (P.visit_few G R real.regular) ?_ ?_ budget.incidence
  · intro c Y hy
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (early.visit_starts c Y hy)
      (mul_le_mul_of_nonneg_right (real.visit_size budget.large Y hy) nonneg)) (by norm_num))
      budget.sets
  · intro v
    rw [Fintype.card_fin]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (misses_few (B := B) (m := m) (e := e) (b := b) (l := l) (z := z) classes early v)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rd) nonneg)) (by norm_num)) budget.points

end TotalColoring.Host.Parts.WalkInput
