import MultiInputs.Conditions
import MultiInputs.Run
import MultiInputs.Weights
import MultiEntry.Theorem

/-! Initial conditions for the actual host, with the choice of
the reserve preceding the choice of the test family. -/

namespace MultiTotal.Inputs

open Finset Graph TotalColoring.Host Prepare Division Division.Frame Iteration
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

variable [Fintype J] {degree : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q degree) p)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

variable [DecidableRel G.underlying.Adj] {n m j a : ℕ} {α : ℕ → ℝ} {β γ ρ ξ g b η z : ℝ}
    {Y : G.Extraction d n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}

private abbrev auxEq (B : Packing C G μ d θ) (N : ℕ) :
    DecidableEq (B.Point (C.Aux G N d)) := inferInstance

set_option maxHeartbeats 1300000 in
include pads in
theorem initial [inst : DecidableEq (B.Point (C.Aux G N d))]
    (ready : Ready N d) (bounds : G.PadBounds P N d)
    (degree₀ : G.delta = d) (reg : ∀ x, G.deg x = d) (odd : G.OddCuts)
    (mult : (G.padHost C.pads Q).mu ≤ μ)
    (virt : R.W = G.virt C.pads Q)
    (lay : R.frame.Layout Y Z₀ η θ) (v : R.frame.Values N j (3*b) η β)
    (gap : R.frame.g = g)
    (s : Parameters μ N j g (3*b) η θ z β γ) (np : 8 ≤ N) (tp : 0 < θ)
    (scale : Scale p (exponent a j) μ N j d g b η θ z β)
    (cap : ∀ i, pairedWeight C G d i ≤ 1)
    (X : Finset (Finset (B.Point (C.Aux G N d))))
    (xs : ∀ U ∈ X, U ⊆ R.regularSet ∧ U.card ≤ d)
    (xf : ∀ x, (X.filter fun U => x ∈ U).card ≤ d^a) :
    ∃ H, X ⊆ H ∧ R.neighborhoods ⊆ H ∧
      Regular R.plan (left B N) (right B N) H d N (a+6) ∧
      ∃ l, Setting R.frame Y Z₀ (longSide B N) (shortSide B N) (pairedWeight C G d) H
        j (exponent a j) l (3*b) η θ z := by
  have eq : inst = auxEq B N := Subsingleton.elim _ _
  subst inst
  exact conditions R pads ready bounds degree₀ reg odd mult virt lay v gap s np tp scale cap X xs xf

end
end MultiTotal.Inputs

namespace MultiTotal.Graph.Extraction.Host

open Finset Division Division.Frame Prepare Inputs Selection TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableEq V] [DecidableRel G.underlying.Adj]
    {N d n m μ j e : ℕ} {α : ℕ → ℝ} {β γ r a θ η τ g b z : ℝ}
    {Y : G.Extraction d n N m α r a β γ} {L : Y.later.Tests}
    (Z : Y.Host L μ j g (3*b) θ η τ)

set_option maxHeartbeats 2400000 in
theorem selections (t : ℕ) (s : Parameters μ N j g (3*b) η θ z β γ)
    (np : 8 ≤ N) (tp : 0 < θ) (rate_bound : 3*rate N n ≤ η)
    (scale : Scale (⌈400/τ⌉₊+8) (exponent e j) μ N j d g b η θ z β)
    (degree : G.delta = d) (reg : ∀ x, G.deg x = d) (odd : G.OddCuts)
    (mult : G.mu ≤ μ) (ready : Ready N d)
    (bounds : G.PadBounds (Y.later.hostParts L Y.bound Y.positive Y.first) N d)
    (target : (t:ℝ) ≤ (1-20*z)*d+2) :
    Outcome Z.built.setup.frame (longSide Z.packing N) (shortSide Z.packing N)
      (left Z.packing N) (right Z.packing N) Z.built.setup.neighborhoods
      Z.built.setup.regularSet t N j e z η b := by
  obtain ⟨l,st⟩ := scale.stage
  obtain ⟨_,it⟩ := scale.iteration
  have start := Z.reserve s st it.first degree reg odd mult scale.prep
  have cap : 8*θ ≤ 1 := (s.cap.le.trans (min_le_left _ _)).trans (by norm_num)
  have small (i : Paired (Y.grouping L)) : pairedWeight (Y.grouping L) G d i ≤ η :=
    weight_small Y L rate_bound i.val i.property
  have one : η ≤ 1 := by
    have mp : (1:ℝ) ≤ μ := by exact_mod_cast s.mp
    have top : 1/(2*(μ:ℝ)) ≤ 1 := (div_le_iff₀ (by linarith only [mp] : 0 < 2*(μ:ℝ))).mpr
      (by linarith only [mp])
    linarith only [top,s.bn,s.room]
  refine Inputs.run (u := exponent e j) Z.built.setup t (left Z.packing N)
    (right Z.packing N) (fun i : Paired (Y.grouping L) => i.val)
    (pairedWeight (Y.grouping L) G d) start ?_ reg Z.mult cap target small ?_ ?_
  · rw [Z.built.gap]
    exact scale
  · intro i
    exact ⟨_,padTests_mem Z.packing N i,left_sub Z.packing N i,right_sub Z.packing N i⟩
  · exact Inputs.initial (Y := Y) (Z₀ := L) Z.built.setup Z.pads ready bounds degree reg odd
      Z.mult Z.built.virtual (layout_for Z.built.setup Z.built.layout) Z.built.values Z.built.gap s np tp scale
      (fun i => (small i).trans one)

end
end MultiTotal.Graph.Extraction.Host
