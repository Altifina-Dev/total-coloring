import MultiAccounting.Conclusion
import MultiAccounting.Labels
import MultiAccounting.GroupSize
import MultiInputs.Theorem

/-! Proposition 14.3 from the fixed-multiplicity extraction.
The common threshold in Inputs.threshold is independent of the order
and of the test family subsequently prescribed on the regular points. -/

namespace MultiTotal.Accounting

open Finset Graph TotalColoring.Host Inputs Restriction Division Division.Frame
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p t : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

variable [Fintype J] {degree : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q degree) p)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

private abbrev auxEq (B : Packing C G μ d θ) (N : ℕ) :
    DecidableEq (B.Point (C.Aux G N d)) := inferInstance

variable {j e : ℕ} {z η b : ℝ}

set_option maxHeartbeats 1800000 in
include pads in
theorem conclude_for [inst : DecidableEq (B.Point (C.Aux G N d))]
    (virt : R.W = G.virt C.pads Q) (reg : ∀ x, G.deg x = d)
    (r : Ready N d) (bounds : G.PadBounds P N d)
    (ne : ∀ i, (P.part (P.opposite (C.head i))).Nonempty)
    (pos : 0 < z) (td : t ≤ d)
    (out : Outcome R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      R.neighborhoods R.regularSet t N j e z η b) :
    Conclusion R t j e z η b := by
  have eq : inst = auxEq B N := Subsingleton.elim _ _
  subst inst
  exact conclude R pads virt reg r bounds ne pos td out

end
end MultiTotal.Accounting

namespace MultiTotal.Graph.Extraction

open Accounting Finset Division Division.Frame Prepare Inputs Selection TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableEq V] [DecidableRel G.underlying.Adj]
    {N d n m μ j e : ℕ} {α : ℕ → ℝ} {β γ r a θ η τ g b z : ℝ}
    {Y : G.Extraction d n N m α r a β γ} {L : Y.later.Tests}
    (Z : Y.Host L μ j g (3*b) θ η τ)

set_option maxHeartbeats 2400000 in
theorem Host.stages (t : ℕ) (s : Parameters μ N j g (3*b) η θ z β γ)
    (np : 8 ≤ N) (tp : 0 < θ) (rate_bound : 3*rate N n ≤ η)
    (scale : Scale (⌈400/τ⌉₊+8) (exponent e j) μ N j d g b η θ z β)
    (degree : G.delta = d) (reg : ∀ x, G.deg x = d) (odd : G.OddCuts)
    (mult : G.mu ≤ μ) (ready : Ready N d)
    (bounds : G.PadBounds (Y.later.hostParts L Y.bound Y.positive Y.first) N d)
    (target : (t:ℝ) ≤ (1-20*z)*d+2) :
    Conclusion Z.built.setup t j e z η b :=
  conclude_for Z.built.setup Z.pads Z.built.virtual reg ready bounds (group_ne Y L)
    s.zp (by
      apply Nat.cast_le (α := ℝ) |>.mp
      linarith only [target,scale.slack])
    (Z.selections t s np tp rate_bound scale degree reg odd mult ready bounds target)

set_option maxHeartbeats 2400000 in
theorem proposition_14_3 (Y : G.Extraction d n N m α r a β γ) (L : Y.later.Tests)
    (c : Cutoffs N n) (parts : Y.later.FixedPartBounds c L a (fixedScale μ))
    (t : ℕ) (s : Parameters μ N j g (3*b) η θ z β γ)
    (np : 8 ≤ N) (tp : 0 < θ) (rate_bound : 3*rate N n ≤ η)
    (scale : Scale (⌈400/τ⌉₊+8) (exponent e j) μ N j d g b η θ z β)
    (degree : G.delta = d) (reg : ∀ x, G.deg x = d) (odd : G.OddCuts)
    (mult : G.mu ≤ μ) (ready : Ready N d)
    (large : 100*μ ≤ d) (hr : 100*r ≤ 1) (ha : a ≤ 1/10000)
    (small : a ≤ 1/(100*μ:ℝ)) (tiny : 2*c.θ ≤ 1/(100*μ:ℝ))
    (tc : c.θ ≤ θ) (hp : 0 < τ)
    (target : (t:ℝ) ≤ (1-20*z)*d+2) :
    ∃ Z : Y.Host L μ j g (3*b) θ η τ,
      Z.built.setup.ExactLabels ∧ Conclusion Z.built.setup t j e z η b := by
  obtain ⟨Z,exactLabels⟩ := Y.grouped_host_exact L c j g (3*b) parts reg s.mp mult ready large hr ha
    small tiny tc tp rate_bound hp
  exact ⟨Z,exactLabels,Z.stages t s np tp rate_bound scale degree reg odd mult ready
    (Y.pad_bounds L c parts hr ha) target⟩

end
end MultiTotal.Graph.Extraction
