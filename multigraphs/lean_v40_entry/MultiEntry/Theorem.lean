import MultiEntry.Outcome

/-! Initial split on the host constructed from Proposition 14.1.
No set of the later test family is needed for either the preparation
or this choice of reserve. -/

namespace MultiTotal.Graph.Extraction.Host

open Finset Division Division.Frame Prepare
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableEq V] [DecidableRel G.underlying.Adj]
    {N d n m μ j l : ℕ} {α : ℕ → ℝ} {β γ r a θ η τ g b z : ℝ}
    {Y : G.Extraction d n N m α r a β γ} {L : Y.later.Tests}
    (Z : Y.Host L μ j g b θ η τ)

open Entry

set_option maxHeartbeats 600000 in
theorem reserve {t : ℝ} (s : Parameters μ N j g b η θ z β γ)
    (q : StageScale (⌈400/τ⌉₊+8) 2 μ N j d l g b η θ z β)
    (sc : FirstScale (⌈400/τ⌉₊+8) μ j d b η θ z t)
    (degree : G.delta = d) (reg : ∀ x, G.deg x = d) (odd : G.OddCuts)
    (mult : G.mu ≤ μ) (cs : CanSample N μ d) :
    Z.built.setup.Started (Prepare.padTests Z.packing N) N j b η z t Y L := by
  have h := Z.prepare s q degree reg odd sc.big mult cs
  let R := Z.built.setup
  have sg : Parameters μ N j R.frame.g b η θ z β γ := by
    rw [show R.frame.g = g from Z.built.gap]
    exact s
  have qs : StageScale (⌈400/τ⌉₊+8) 2 μ N j d l R.frame.g b η θ z β := by
    rw [show R.frame.g = g from Z.built.gap]
    exact q
  exact R.reserve_start Z.built.layout Z.built.values sg qs sc h

end
end MultiTotal.Graph.Extraction.Host
