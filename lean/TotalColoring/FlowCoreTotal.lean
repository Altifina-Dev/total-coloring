import TotalColoring.FlowCore
import TotalColoring.FlowCoreTerminals
import TotalColoring.FlowDirectCounts
import TotalColoring.FlowTable

/-! Section 7. A direct transfer ending in a paired core comes
from one of the exceptional misses assigned to that core. Include
these alongside the ordinary transfers in the two discrepancy bounds. -/

namespace TotalColoring.Host.Parts

open Finset Flow StoppedWalk
open scoped Classical

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]
    (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℝ} {d n : ℕ} {S : C → Finset (P.Vertex G L d)}

def TerminalCounts (κ : ℝ) (x : Index S → Pick (P.Vertex G L d) n) : Prop :=
  ∀ i, P.opposite i ≠ i →
    (∀ c, ((terminals x (P.originalCore G L d i) c).card : ℝ) ≤
      (10 + 6 * 85^4) * ⌈P.width i / d⌉₊) ∧
    (∑ c, ((terminals x (P.originalCore G L d i) c).card : ℝ)) ≤ κ * P.width i

variable {P G} {γ η s m e b l z κ : ℝ} {N j r : ℕ} {R : P.Rows G L d}
    {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {T : Flow.Table (P.misses G B) n}
    {x : Index (P.misses G B) → Pick (P.Vertex G L d) n}

theorem TransferLaw.terminal_bound (law : P.TransferLaw G Q B z l T)
    (pos : ∀ i, 0 < T.law.atom i (x i)) (X) (hX : X ∈ P.pairedCores G L d) (c : Fin r) :
    ((terminals x X c).card : ℝ) ≤
      (coreColor x X c).card + (((P.assigned G Q z X).filter (B.free c)).card : ℝ) := by
  rw [← Nat.cast_add, Nat.cast_le]
  refine terminals_le x X c (fun a => (P.assigned G Q z X).filter (B.free a)) ?_
  intro i nd hit
  have p := pos i
  generalize x i = a at p nd hit
  obtain ⟨y, _ | w⟩ := a
  · change 0 < T.direct i.1 i.2.val y at p
    rw [law.1] at p
    exact mem_filter.mpr ⟨(P.direct_core_iff G Q z B _ p hX).mp hit,
      (P.direct_support G Q z B _ p).2.1⟩
  cases nd

namespace WalkInput

variable (h : P.WalkInput G R Q N j γ η)

include h

theorem terminal_counts (law : P.TransferLaw G Q B z l T)
    (a : P.Classes G R Q (P.assignments G Q z) J γ s)
    (early : P.Early G R B (P.tests G Q γ m e b l z) γ s)
    (lp : 0 < l) (zp : 0 < z) (tiny : 64 * η ≤ κ * z)
    (reserve : Restore.allowance d ≤ κ * d / 8)
    (pos : ∀ i, 0 < T.law.atom i (x i)) (ordinary : P.OrdinaryCounts G κ x) :
    P.TerminalCounts G κ x := by
  intro i hi
  let X := P.originalCore G L d i
  have bound := law.terminal_bound pos X (P.originalCore_mem G L d i hi)
  obtain ⟨each, total⟩ := ordinary i hi
  have width := h.sizes.width_low i hi
  have kp : 0 < κ := pos_of_mul_pos_left (show 0 < κ * z by linarith only [tiny, h.eta_pos])
    zp.le
  constructor
  · intro c
    have dp : (0 : ℝ) < d := Nat.cast_pos.mpr h.ready.pos
    have ceilp : 0 < ⌈P.width i / d⌉₊ := Nat.cast_pos.mp
      ((div_pos ((half_pos dp).trans_le width) dp).trans_le (Nat.le_ceil _))
    have ceil1 : (1 : ℝ) ≤ ⌈P.width i / d⌉₊ := by exact_mod_cast ceilp
    have long : ((coreColor x X c).card : ℝ) ≤ 10 * ⌈P.width i / d⌉₊ := by
      exact_mod_cast (each c).le
    have short := h.direct_count (Q := Q) (B := B) (z := z) (q := returnTime m γ e b l)
      early lp c X
    exact (bound c).trans ((add_le_add long short).trans (by linarith only [ceil1]))
  · refine (sum_le_sum (fun c _ => bound c)).trans ?_
    rw [sum_add_distrib, ← Nat.cast_sum, sum_coreColor]
    have short := h.direct_total_small a early zp tiny reserve X
    have le : κ * d / 4 ≤ κ * P.width i / 2 := by
      linarith only [mul_le_mul_of_nonneg_left width kp.le]
    exact (add_le_add total.le (short.trans le)).trans (by linarith)

end WalkInput
end TotalColoring.Host.Parts
