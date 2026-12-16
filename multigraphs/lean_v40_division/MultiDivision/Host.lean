import MultiDivision.Boundary
import MultiDivision.Exclude
import MultiDivision.Scale

/-! The boundary colors and exterior exclusions on the original
extraction. The result also keeps the earlier stage data for
the incidence, parity and signed-difference estimates. -/

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect Bits TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def ExteriorColors (c : Cutoffs N n) (p r : ℕ) (ν : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p))
    (f : ↥(Z.exterior G D) → Fin r ⊕ Fin p),
    (∀ x, ¬A.hit (f x) x.val) ∧
    (∀ x y, (constraint G.underlying D (weightThreshold σ)
      (Z.exterior G D) (Z.targets G D X.A)).Adj x.val y.val → f x ≠ f y) ∧
    X.Exclusions c ν f

def SplitHost (c : Cutoffs N n) (p j r h m : ℕ) (t η ε L κ ν δ : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.Split G P B (X.smallPart c) p j r h m c.θ η t ε L κ ν (weightThreshold σ) σ δ β
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {p j r h m : ℕ} {t η ε L z cap τ κ ν δ : ℝ}

set_option maxHeartbeats 2600000 in
theorem ColoredHost.divide {k w : ℕ}
    (input : X.ColoredHost c p j r h m t η ε L κ ν δ)
    (concl : X.Conclusions c (weightThreshold σ))
    (thin : 3*rate N n ≤ 100*σ) (pal : r+p=D+2)
    (params : TotalColoring.Kempe.Scale p D k w (σ^2) ν (weightThreshold σ)) :
    X.SplitHost c p j r h m t η ε L κ ν δ ∧ X.ExteriorColors c p r ν := by
  obtain ⟨B,pads,host,mult,gap,law,late⟩ := input
  obtain ⟨contacts,out⟩ := X.exterior_contacts c thin
  have split := late.divide X.positive contacts out (X.target_two c concl) params pal
  refine ⟨⟨B,pads,host,mult,gap,law,split⟩,?_⟩
  obtain ⟨Z,paint,M,A,f,joined,_⟩ := split.boundary out
  exact ⟨A,f,joined.free,joined.labels.proper,X.exclusions c concl thin f joined.labels⟩

end
end MultiTotal.Graph.Extraction
