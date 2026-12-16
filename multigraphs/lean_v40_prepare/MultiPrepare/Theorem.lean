import MultiGrouped.Theorem
import MultiPrepare.Pad
import MultiPrepare.Outcome
import MultiPrepare.Repair

/-! Preparation for odd degree in Proposition 14.3. All neighborhoods
and all padding graphs are included before either matching is chosen.
The preliminary matching contributes no early color. -/

namespace MultiTotal.Graph.Setup

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

open Division Division.Frame

variable [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d}

open Prepare TotalColoring.EvenHost
variable (R : Setup B S p) {N : ℕ}

variable [Fintype F]

def Prepared (Z : Finset (Finset (B.Point U))) (N : ℕ) : Prop :=
  ∃ M X D F' W, Repair (S.graph B) R.regularSet B.ix M X (R.neighborhoods ∪ Z) N μ d D F' W ∧
    EvenStart (S.graph B) R.regularSet B.ix M D F' W μ d

variable [DecidableRel G.underlying.Adj] {n m j l : ℕ}
    {α : ℕ → ℝ} {β γ r a b η z : ℝ}
    {Y : G.Extraction d n N m α r a β γ} {L : Y.later.Tests}

theorem prepared (layout : R.frame.Layout Y L η θ) (v : R.frame.Values N j b η β)
    (s : Parameters μ N j R.frame.g b η θ z β γ)
    (q : StageScale p 2 μ N j d l R.frame.g b η θ z β)
    (degree : G.delta = d) (reg : ∀ x, G.deg x = d) (odd : G.OddCuts)
    (dp : 2 ≤ d) (mult : G.mu ≤ μ) (hm : H.mu ≤ μ) (cs : CanSample N μ d)
    (Z : Finset (Finset (B.Point U))) (large : ∀ T ∈ Z, (T.card:ℝ) ≤ 2001*N*d)
    (load : ∀ x, (Z.filter fun T => x ∈ T).card ≤ 2*d) : R.Prepared Z N := by
  obtain ⟨M,X,D,F',W,h⟩ := R.repair layout v s q degree reg odd dp mult hm cs Z large load
  exact ⟨M,X,D,F',W,h,h.even_start R.regular_deg s.mp (R.bundle_le hm)⟩

end
end MultiTotal.Graph.Setup


namespace MultiTotal.Graph.Extraction.Host

open Finset Division Division.Frame Prepare
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableEq V] [DecidableRel G.underlying.Adj]
    {N d n m μ j l : ℕ} {α : ℕ → ℝ} {β γ r a θ η τ g b z : ℝ}
    {Y : G.Extraction d n N m α r a β γ} {L : Y.later.Tests}
    (Z : Y.Host L μ j g b θ η τ)

set_option maxHeartbeats 600000 in
theorem prepare (s : Parameters μ N j g b η θ z β γ)
    (q : StageScale (⌈400/τ⌉₊+8) 2 μ N j d l g b η θ z β)
    (degree : G.delta = d) (reg : ∀ x, G.deg x = d) (odd : G.OddCuts)
    (dp : 2 ≤ d) (mult : G.mu ≤ μ) (cs : CanSample N μ d) :
    Z.built.setup.Prepared (Prepare.padTests Z.packing N) N := by
  let R := Z.built.setup
  have sg : Parameters μ N j R.frame.g b η θ z β γ := by
    rw [show R.frame.g = g from Z.built.gap]
    exact s
  have qs : StageScale (⌈400/τ⌉₊+8) 2 μ N j d l R.frame.g b η θ z β := by
    rw [show R.frame.g = g from Z.built.gap]
    exact q
  refine R.prepared Z.built.layout Z.built.values sg qs degree reg odd dp
    mult Z.mult cs _ (Prepare.padTests_size Z.packing N Z.pads) ?_
  intro x
  refine le_trans (le_of_eq (congrArg Finset.card ?_))
    (Prepare.padTests_few Z.packing N Y.positive x)
  ext S
  simp only [mem_filter]

end
end MultiTotal.Graph.Extraction.Host
