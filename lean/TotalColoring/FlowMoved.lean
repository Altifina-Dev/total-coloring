import TotalColoring.FlowLaunch
import TotalColoring.FlowChange
import TotalColoring.FlowRealize
import TotalColoring.FlowContact
import TotalColoring.FlowAvoidGuard
import TotalColoring.FlowAvoidChosen
import TotalColoring.FlowTransferBudget
import TotalColoring.FlowPlan

/-! Interface between the transfers and the simultaneous path selection.
The transfer estimate is needed only at live vertices that are still
waiting. Physical counts are controlled through the change of rows. -/

namespace TotalColoring.Host.Parts

open Finset StoppedWalk Oriented.System Flow Round
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L τ₁ τ w θ K : ℝ} {d r n a : ℕ}
    (R : P.Rows G L d) {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (B : Oriented.System.Classes (P.unionGraph G J) (Fin r))
    (D : Oriented.System (Fin r) (P.liveZone G L d) n (τ₁ / d) τ)
    {X : Finset V} {A : Finset (Finset V)}
    (link : D.Link G X A (.inl : V ↪ P.Vertex G L d) w θ K)
    (S : D.Plan link a)

structure Moved (κ ν δ : ℝ) (H : Transfers (P.Vertex G L d) (Fin r))
    (M : Oriented.System.Classes (P.activeGraph G R) (Fin r)) : Prop where
  mat : D.Realization H M
  pre : Protected link S H M
  previous : ∀ c i, (∑ y ∈ (P.liveZone G L d).filter (M.free c),
    if link.weight i y ≤ θ then link.weight i y else 0) ≤ ν
  loss : ∀ v ∈ P.liveZone G L d, (∀ c, ¬M.free c v) →
    D.transferMass link S H v ≤ (r:ℝ)*τ + δ*d
  balanced : ∀ i, P.opposite i ≠ i →
    BalancedSteps D H M (P.originalPart G L d i) (P.originalPart G L d (P.opposite i))
  changes : ∀ i, P.opposite i ≠ i →
    let U := P.originalPart G L d i
    let W := P.originalPart G L d (P.opposite i)
    (∀ c, |M.discrepancy U W c - B.discrepancy U W c| ≤ (10 + 6 * 85^4) * ⌈P.width i / d⌉₊) ∧
    (∑ c, |M.discrepancy U W c - B.discrepancy U W c|) ≤ κ * P.width i
  off : ∀ c y v, y ∉ H.used c → (M.edge c y v ↔ B.edge c y v)
  sites : ∀ v, ((univ.filter fun c => v ∈ H.used c).card : ℝ) ≤ eighth d
  sets : ∀ c, ∀ Y ∈ P.visitSets G R, ((Y ∩ H.used c).card : ℝ) ≤ eighth d

end
end TotalColoring.Host.Parts
