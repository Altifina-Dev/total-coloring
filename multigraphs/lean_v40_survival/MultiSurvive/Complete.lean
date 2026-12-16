import MultiSurvive.Color
import MultiSurvive.Result
import MultiSurvive.Large

/-! The colored replacement is on the uncolored graph of the
very same matchings that carry all the estimates for 5.5. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

open TotalColoring.Oriented

def Completed (pieces : I → Prop) (p j r h m : ℕ) (θ η t ε L κ ν scale σ δ β : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    Tracks G P Q pieces j θ R ∧
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (T Z : Fin r → Finset (↥((H).inside (X)))) (paths : System.Trial (↥(X)) (Fin r) m → Prop)
      (paint : ↥(X) → Option (Fin r)),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      Walk.Painted (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
        U₁ T Z S A B k G.underlying O W (original G P N d) (testPart G P N d)
        d scale δ ((σ^2)^2) ν paths paint ∧
      Walk.SiteCounts (H₀) U₁ Z (testPart G P N d) m d ∧
      Remaining G P Q A B S R F Z paint p η κ δ ∧
      Result G P Q pieces Z R p j k θ η β

variable {G P Q} {p m : ℕ} {ε κ ν scale σ δ β : ℝ} {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 2400000 in
theorem TrackedLateInput.complete
    (input : TrackedLateInput G P Q pieces p j r h m θ η t ε L κ ν scale σ δ O W)
    (host : ∀ v, (H).deg v = d) (geo : G.SmallBounds P pieces d θ η)
    (gap : (H).HostGap d N β) (large : Large p d N m j θ η t β)
    (psum : p+r = d+2) (tiny : 400*θ < 4*share j) (cost : κ + 4*δ ≤ (4*share j)/10000) :
    Completed G P Q pieces p j r h m θ η t ε L κ ν scale σ δ β O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,track,c,U,T,Z,paths,paint,ok,done,changes,rem⟩ := input
  refine ⟨K',inst,A,B,S,R,R',F,k,track,c,U,T,Z,paths,paint,ok,done,changes,rem,?_⟩
  have budget := large.budget k c.setting.scale.lower c.first.high
  exact ok.lemma_11_1 c rem host large.scale changes done.matchings done.separate psum
    track geo gap budget tiny large.six large.tail cost

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ σ a : ℝ} (X : G.Extraction D n N J α σ a β γ)

def ColoredHost (c : Cutoffs N n) (p j r h m : ℕ) (t η ε L κ ν δ : ℝ) : Prop :=
  let Z := X.later.absorb (X.later.tests c)
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.Completed G P B (X.smallPart c) p j r h m c.θ η t ε L κ ν (weightThreshold σ) σ δ β
      (Z.exterior G D) (Z.targets G D X.A)

variable {X} {c : Cutoffs N n} {p j r h m : ℕ} {t η ε L z cap τ κ ν δ : ℝ}

open TotalColoring.Reserve

set_option maxHeartbeats 2300000 in
theorem TrackedLateHost.complete
    (input : X.TrackedLateHost c p j r h m t (3*rate N n) ε L κ ν δ)
    (concl : X.Conclusions c (weightThreshold σ)) (reg : ∀ v, G.deg v = D)
    (large : Stage.Large p D N m j c.θ (3*rate N n) t β)
    (psum : p+r = D+2) (tiny : 400*c.θ < 4*share j) (cost : κ + 4*δ ≤ (4*share j)/10000) :
    X.ColoredHost c p j r h m t (3*rate N n) ε L κ ν δ := by
  obtain ⟨B,pads,host,mult,gap,law,late⟩ := input
  exact ⟨B,pads,host,mult,gap,law,
    late.complete host (X.small_bounds c concl reg) gap large psum tiny cost⟩

end
end MultiTotal.Graph.Extraction
