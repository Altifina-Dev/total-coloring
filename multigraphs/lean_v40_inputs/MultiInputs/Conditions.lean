import MultiInputs.Paired
import MultiInputs.AllTests
import MultiInputs.Scale
import MultiEntry.Outcome
import MultiIteration.Setting

/-! The reserve does not depend on the prescribed tests. After
the tests are given, add both shores of every padding block and
both kinds of neighborhoods. Only paired blocks are used for
virtual exchanges. -/

namespace MultiTotal.Inputs

open Finset Graph TotalColoring.Host Prepare Division Division.Frame Iteration
open scoped Classical
noncomputable section

section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}
    [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d} (R : Setup B S p)

variable [DecidableRel G.underlying.Adj] {n N m : ℕ}
    {α : ℕ → ℝ} {β γ r a η : ℝ} {Y : G.Extraction d n N m α r a β γ} {L : Y.later.Tests}

private abbrev comparePoint (B : Packing C G μ d θ) (U : Type) : DecidableEq (B.Point U) :=
  inferInstance

theorem layout_for (lay : R.frame.Layout Y L η θ) [inst : DecidableEq (B.Point U)] :
    R.frame.Layout Y L η θ := by
  have eq : inst = comparePoint B U := Subsingleton.elim _ _
  subst inst
  exact lay

theorem capacity_for [inst : DecidableEq (B.Point U)] (lay : R.frame.Layout Y L η θ)
    (tp : 0 < θ) (i : J) :
    (((R.frame.layer R.frame.A R.frame.D).B i).card:ℝ) ≤
      numberBound μ d (2*η*d^2) θ := by
  have eq : inst = comparePoint B U := Subsingleton.elim _ _
  subst inst
  exact (congrArg (fun X : Finset (B.Point U) => (X.card:ℝ)) (R.block i)).trans_le
    (R.capacity lay tp i)

end

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

variable [Fintype J] {degree : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q degree) p)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

variable [DecidableRel G.underlying.Adj] {n m j a : ℕ} {α : ℕ → ℝ} {β γ ρ ξ g b η z : ℝ}
    {Y : G.Extraction d n N m α ρ ξ β γ} {Z₀ : Y.later.Tests}

def exponent (a j : ℕ) := max (a+6) (6*j*j+j+10)

set_option maxHeartbeats 1300000 in
include pads in
theorem conditions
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
  obtain ⟨l,sc⟩ := scale.iteration
  obtain ⟨H,xh,nh,tests⟩ := all_tests R ready bounds reg mult lay v.size s sc.big np X xs xf
  have shores := paired_shores R pads virt ready bounds reg cap
  refine ⟨H,xh,nh,tests,l,lay,v,?_,?_,degree₀,reg,odd,le_max_right _ _,?_,shores,?_⟩
  · rw [gap]
    exact s
  · rw [gap]
    exact sc
  · intro i
    exact capacity_for R lay tp i
  · refine ⟨tests.sets,?_,tests.one,tests.high,fun i => tests.left i.val,
      fun i => tests.right i.val⟩
    intro x
    exact (tests.few x).trans (Nat.pow_le_pow_right ready.pos (le_max_left _ _))

end
end MultiTotal.Inputs
