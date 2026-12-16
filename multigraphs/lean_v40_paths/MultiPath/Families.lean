import MultiPath.Shared
import MultiCut.Returns

/-! One recoloring, the two path families, and the same host
for the original count estimates. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

def Paths (j r h m : ℕ) (θ η t ε L z cap τ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    let T := Walk.step A B (actual (H₀) (narrow (H) (X) R') (k:ℝ))
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    Returns S T Y h d L ∧
    4 * η ≤ 0.49 * z ∧
    Both G P Q A B S Y (G.liftNames P Q F) R' r h m k (4*share j) η L z (cap/d) τ

set_option maxHeartbeats 2600000 in
theorem path_families {q α n t₀ ε σ z a v cap τ : ℝ} {m : ℕ} (qp : 0 < q) (ap : 0 < α) (al : α ≤ 1/2)
    (host : ∀ x, (H).deg x = d) (hd : OriginalDensity G P d N q α) (size : 1.9 * n ≤ N)
    (bound : ErrorBound d j t (4*share j) n (q*α/100))
    (tiny : 2.5 * (q*α/100) ≤ 0.9 * n) (small : 1000 * η ≤ 1) (tp : 0 < t₀)
    (enough : 4 / t₀ ≤ n) (lp : 0 < L) (ep : 0 < ε)
    (budget : t₀ + 2 * (100 / (4*share j)) ^ 2 * q + 600 * n * ε / (4*share j) ≤ 1 / L)
    (half : d ≤ 2*r) (big : 2 ≤ η*d)
    (room : 9 * (4 * η * d / ε) + allowance d ≤ d)
    (area : 10 * (1+L) * (20 + 30/(4*share j)) / (4*share j) ≤ N)
    (loss : ∀ u : ℝ, |u - (4*share j) / 4 * d| ≤ 3 →
      SmallLoss d (routingTime (4*share j) n t₀ q α) (4*share j) L t ((Real.log d)^2)
        (2*10^8*(d:ℝ)^((1:ℝ)/3)) (2*(Real.log d)^2) u)
    (sc : ∀ u : ℝ, (4*share j)*d/5 ≤ u →
      StopScale d m (4*share j) η u t ((Real.log d)^2) (2*10^8*(d:ℝ)^((1:ℝ)/3))
        (2*(Real.log d)^2) σ z n q (q*α/100) (a/d) (v/d) (cap/d) τ (τ/4))
    (chosen : ForCounts G P Q j r (routingTime (4*share j) n t₀ q α) θ η t ε L) :
    Paths G P Q j r (routingTime (4*share j) n t₀ q α) m θ η t ε L z cap τ := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,c,ret,_⟩ :=
    routed G P Q qp ap al host hd size bound tiny small tp enough lp ep budget chosen
  have stop := sc k c.setting.scale.lower
  refine ⟨K',inst,A,B,S,R,R',F,k,c,ret,stop.core,?_⟩
  exact c.both qp ap al host rfl hd size bound half big ep room lp
    (by unfold routingTime duration; omega) area (loss k c.setting.scale.close) stop ret

end
end MultiTotal.Stage

namespace MultiTotal.Graph.Extraction

open TotalColoring.Host Selection Protect
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N J α r a β γ)

def PathHost (c : Cutoffs N n) (j r h m : ℕ) (t η ε L z cap τ : ℝ) : Prop :=
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.Paths G P B j r h m c.θ η t ε L z cap τ

end
end MultiTotal.Graph.Extraction
