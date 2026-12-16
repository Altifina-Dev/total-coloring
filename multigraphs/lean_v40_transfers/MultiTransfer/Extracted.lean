import MultiTransfer.Paper
import MultiBalance.PaperChoices

/-! The transfer conclusions on the padded host of Theorem 5.1. -/

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def TransferHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ κ ν : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.PathTransfers G P B j r h m c.θ η t ε L z cap τ κ ν (weightThreshold σ)
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {j r h m : ℕ} {t η ε L z cap τ κ ν : ℝ}

set_option maxHeartbeats 2600000 in
theorem PathHost.transfers (ph : X.PathHost c j r h m t η ε L z cap τ)
    (rate : 3 * Selection.rate N n ≤ 100 * σ) (np : 0 < N)
    (row : τ+5*cap ≤ 1/2) (ht : 0 < weightThreshold σ) (pos : 0 ≤ σ)
    (tiny : 100*σ ≤ (weightThreshold σ)^3/100)
    (ready : Walk.Affordable D r (Walk.flowLength (4*TotalColoring.Reserve.share j) L h)
      N (4*TotalColoring.Reserve.share j) ε τ (2048*10^8/L) κ ν (weightThreshold σ) (100*σ))
    (bounds : ∀ u : ℝ, (4*TotalColoring.Reserve.share j)*D/5 ≤ u →
      12*η*D + 2*(Real.log D)^2 ≤ ε*u/2 ∧
      9 * (4 * η * D / ε) + Stage.allowance D ≤ κ*D/10) :
    X.TransferHost c j r h m t η ε L z cap τ κ ν := by
  obtain ⟨contacts,away⟩ := X.exterior_contacts c rate
  obtain ⟨B,pads,host,mult,gap,law,path⟩ := ph
  exact ⟨B,pads,host,mult,gap,law,path.transfers contacts away host np row ht pos tiny ready bounds⟩

end
end MultiTotal.Graph.Extraction
