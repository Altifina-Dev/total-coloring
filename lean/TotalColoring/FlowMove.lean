import TotalColoring.FlowMoved

/-! Simultaneous physical transfers of every initial miss. This
uses only the host data, the graph-specific transfer law and
the uniform numerical conditions. -/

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

variable {κ ν δ : ℝ} {a : ℕ} (S : (h.system early half u realized mixed z).Plan link a)

include law

theorem move (classes : P.Classes G R Q (P.assignments G Q z₀) J γ s) (rd : r ≤ d)
    (budget : TransferBudget L γ z₀ l η w₀ θ κ ν τ δ n₀ n d) :
    let D := h.system early half u realized mixed z
    ∃ H M, P.Moved G R B D link S κ ν δ H M := by
  let D := h.system early half u realized mixed z
  obtain ⟨k,v⟩ := budget.visits
  obtain ⟨q,inc,guard⟩ := budget.guard
  obtain ⟨t,fee,room⟩ := budget.light
  obtain ⟨x,pos,safe,watch,terminal,light,good⟩ :=
    h.launch early half u realized mixed z link law classes rd budget.lp budget.length
      budget.small budget.tiny budget.reserve budget.big v budget.ht budget.low budget.little
      inc guard link.light link.ht link.light_nn link.light_mass link.light_rows link.light_tiny
      fee room
  let batch := h.batch (law := law) classes early half x pos (near := D.nearEnd link) safe
  let H := D.fixed link x
  have size : (((2*n₀+1)*k : ℕ) : ℝ) ≤ Round.eighth d := by
    push_cast
    exact v.size
  refine ⟨H,batch.switched,h.realized_transfer early half u realized mixed z link x batch classes,
    safe.protected batch S,link.previous batch light,?_,
    h.balanced_transfer early half u realized mixed z link x batch,
    h.change_signed (law := law) early half x pos terminal batch,
    fun _ _ y out => batch.off out y,?_,?_⟩
  · intro y hy out
    have away (c) : y ∉ Flow.ends (P.liveZone G L d) x c := fun hit =>
      out c ((batch.free hy c).mpr hit)
    have other := h.avoid_chosen early half u realized mixed z link H law x pos safe watch
      v.size rfl (fun v w => (D.fixed_at link x v w).mp) y hy
    simpa only [Fintype.card_fin] using
      D.guard_transfer link S H x rfl good y hy away (other.trans (budget.loss r rd))
  · intro y
    refine le_trans (Nat.cast_le.mpr ?_) size
    refine le_trans ?_ (Nat.le_mul_of_pos_left k (by omega : 0 < 2*n₀+1))
    convert watch.colors y using 1
    congr 2
  · intro c Y hit
    exact (Nat.cast_le.mpr (watch.sets c Y hit)).trans size

end
end TotalColoring.Host.Parts.WalkInput
