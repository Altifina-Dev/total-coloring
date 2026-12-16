import MultiTotalNext.Extraction
import MultiTotalNext.FirstCombined
import MultiTotalNext.PadSelected

/-! The two auxiliary graphs in Theorem 5.1 use exactly the same enlarged
parts. The contact estimate is about distinct neighbors. The density
estimate is about all copies of the edges. -/

namespace MultiTotal.Graph.Extraction

open Finset TotalColoring.Extraction TotalColoring.Host TotalColoring.LargeCore Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N J α r a β γ)

def Holes (T : X.later.Tests) (θ : ℝ) : Prop :=
  let Z := X.later.absorb T
  let H := constraint G.underlying D θ (Z.exterior G D) (Z.targets G D X.A)
  ∀ x, H.degree x ≤ D ∧ ((1-r^2/100)*D ≤ (H.degree x:ℝ) →
    H.neighborFinset x = (Z.exterior G D).filter (G.underlying.Adj x) ∧
    r^2*D^2/4 ≤ ((missingPairs H (H.neighborFinset x)).card:ℝ))

theorem holes (T : X.later.Tests) {θ : ℝ} (rate : 3*Selection.rate N n ≤ 100*r)
    (ht : 0 < θ) (pos : 0 ≤ r) (tiny : 100*r ≤ θ^3/100) (beta : r^2 ≤ θ)
    (small : r^2 ≤ 1) (large : 4 ≤ r^2*D) : X.Holes T θ :=
  fun x => (X.later.absorb T).holes X.bound X.positive X.first (X.outside T) X.old
    (X.later.budget T) rate ht pos tiny beta small large x

def Auxiliary (T : X.later.Tests) : Prop :=
  let Q := X.later.hostParts T X.bound X.positive X.first
  ∃ B : G.PadGraphs Q N D,
    (∀ i, PadSpec N D (G.padDemand Q N D i) (B i)) ∧
    (∀ v, (G.padHost Q B).deg v = D) ∧ (G.padHost Q B).mu ≤ 2 ∧
    ∀ U : Finset (G.PadVertex Q N D), U.card ≤ N * D →
      2 * (((G.padHost Q B).inside U).card : ℝ) ≤ (1 - β) * D * U.card

theorem auxiliary (c : Cutoffs N n) (few : X.later.cores → Prop)
    (ready : Ready N D) (reg : ∀ v, G.deg v = D) (mult : G.mu ≤ 2)
    (hr : 100*r ≤ 1) (ha : a ≤ 1/10000) (hb : β ≤ 1/2) :
    X.Auxiliary (X.later.classify c few) :=
  X.later.build_host _ X.bound X.positive X.first ready reg mult hr ha hb
    (small_rate c) (initial_small c) (fun s _ => (X.later.threshold c few s).2)

end
end MultiTotal.Graph.Extraction
