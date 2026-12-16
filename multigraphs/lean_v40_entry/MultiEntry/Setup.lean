import MultiEntry.Start
import MultiEntry.Capacity
import MultiPrepare.Theorem

/-! Initial comparisons on the actual grouped graph. Both
matchings and the additional deletions remain available, with
all their original test bounds. -/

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


variable [Fintype F] [DecidableRel G.underlying.Adj] {n m j : ℕ}
    {α : ℕ → ℝ} {β γ r a b η z : ℝ}
    {Y : G.Extraction d n N m α r a β γ} {L : Y.later.Tests}

open Entry Layers

omit [Fintype F] in
theorem entry (layout : R.frame.Layout Y L η θ) (tp : 0 < θ) (small : 8*θ ≤ 1)
    (mp : 0 < μ) (dp : 2 ≤ d) (en : 0 ≤ η) (j : ℕ) {Z : Finset (Finset (B.Point U))}
    (h : R.Prepared Z N) :
    ∃ M X D F' W, Repair (S.graph B) R.regularSet B.ix M X (R.neighborhoods ∪ Z) N μ d D F' W ∧
      ∃ idx : B.Point U → Option (Fin p),
        let T := enlarge R.frame (Entry.pair (B.Point U)) idx
        let A' := Layers.active Bool (univ \ (M ∪ D ∪ F')) W
        T.Layout Y L η θ ∧ T.Legal A' ∧
          T.Track A' (d-1) j (allowance μ d η (numberBound μ d (2*η*d^2) θ))
            (5/((d-1:ℕ):ℝ)) := by
  obtain ⟨M,X,D,F',W,repair,_⟩ := h
  have cap (i : J) : (((R.frame.layer R.frame.A d).B i).card:ℝ) ≤
      numberBound μ d (2*η*d^2) θ := by
    change (((R.frame.layer R.frame.A R.frame.D).B i).card:ℝ) ≤ _
    rw [R.block]
    exact R.capacity layout tp i
  exact ⟨M,X,D,F',W,repair,Entry.odd_start R.frame layout rfl mp dp small en
    R.planned.cell cap repair j⟩

end
end MultiTotal.Graph.Setup
