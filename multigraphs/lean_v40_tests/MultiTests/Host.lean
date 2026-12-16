import MultiTests.Join
import MultiTests.Geometry
import MultiAccounting.Theorem
import MultiPhysical.Sizes

/-! All geometry and labeling hypotheses of the early proof
come from the very host on which the matchings were chosen. -/

namespace MultiTotal.Graph.Extraction

open Accounting Finset Division Division.Frame Prepare Inputs Selection TotalColoring.Host
open scoped Classical
noncomputable section

@[instance_reducible] private def targetIndex {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    (X : G.Extraction d n N m α r a β γ) : Fintype X.later.idx := inferInstance

private theorem contacts_for {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ}
    (X : G.Extraction d n N m α r a β γ) (L : X.later.Tests)
    (ft : Fintype X.later.idx) (h : 3*rate N n ≤ 100*r) :
    First.Contacts G.underlying d r ((X.later.absorb L).exterior G d)
      (@Absorption.targets V E X.later.idx ft _ (X.later.absorb L) G _ d X.A) := by
  have eq : ft = targetIndex X := Subsingleton.elim _ _
  subst ft
  exact Tests.contacts X L h

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableEq V] [DecidableEq E] [DecidableRel G.underlying.Adj]
    {N d n m μ j e r m₁ a : ℕ} {α : ℕ → ℝ} {β γ w c₀ θ η τ₀ g b z₀ : ℝ}
    {ξ t₁ l n₀ β₁ ε κ δ τ τ₁ q z ν σ a₀ t loss₀ L₀ t₀ : ℝ}
    (X : G.Extraction d n N m α w c₀ β γ) (L : X.later.Tests)

local notation "Z₀" => X.later.absorb L

set_option maxHeartbeats 650000 in
theorem early_on_host (Z : X.Host L μ j g (3*b) θ η τ₀)
    (labels : Z.built.setup.ExactLabels) (first : Conclusion Z.built.setup r j e z₀ η b)
    (reg : ∀ x, G.deg x = d) (ready : Ready N d)
    (c : Cutoffs N n) (parts : X.later.FixedPartBounds c L c₀ (fixedScale μ))
    (rate_bound : 3*rate N n ≤ η) (contacts : 3*rate N n ≤ 100*w)
    (hr : 100*w ≤ 1) (ha : c₀ ≤ 1/10000) (tc : c.θ ≤ θ)
    (init : c₀ ≤ ξ) (later : 2*c.θ ≤ ξ)
    (tp : 0 < θ) (tl : θ ≤ 1) (ep : 0 < η) (el : η ≤ 1)
    (large : 1 ≤ Real.sqrt η*d) (room : 10^5*(μ:ℝ)*Real.sqrt η/θ ≤ b)
    (s : Tests.Costs N d r μ (⌈400/τ₀⌉₊+8) j m₁ a θ ξ η t₁ z₀ η b l n₀ γ β₁ β
      ε κ δ τ τ₁ w q z ν σ a₀ t loss₀ L₀ t₀) :
    Tests.Outcome Z.built.setup ((Z₀).exterior G d) ((Z₀).targets G d X.A)
      r j z₀ η b κ δ q w ν := by
  have eq : Z.built.setup.N = N :=
    Nat.eq_of_mul_eq_mul_right X.positive Z.built.values.size
  refine Tests.from_conclusion Z.built.setup _ _ first reg Z.mult labels Z.built.virtual eq
    Z.pads (X.pad_bounds L c parts hr ha) ready (Rows.shape X L parts rate_bound init later)
    (X.group_point L c parts tc) (Rows.part_nonempty X L) ?_ (weight_small X L rate_bound)
    (Regions.extraction_gap X L) (Tests.upper X L c) (contacts_for X L inferInstance contacts)
    (Tests.incl X L) (Tests.neighbor_kept X L) s
  intro i side
  exact Physical.shore_cap Z.packing _ i s.rows.mp X.positive tp tl ep el
    (X.group_weight L rate_bound i) large room side

end
end MultiTotal.Graph.Extraction
