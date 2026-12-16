import MultiAccounting.Boundary
import MultiAccounting.Totals
import MultiInputs.Goal

/-! Proposition 14.3 on the auxiliary graph. The parameters are
z = γ₁ / 20, b = η̄ and t = r. The prescription may test any
regular point, including points beyond the set V of the paper. -/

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

def Conclusion (t j e : ℕ) (z η b : ℝ) : Prop :=
  ∃ k O, Entry.Reserved R.frame O k N j z ∧ ReservedTotals B (C.support G Q degree) O k ∧
    ∀ X : Finset (Finset (B.Point (C.Aux G N d))),
      (∀ U ∈ X, U ⊆ R.regularSet ∧ U.card ≤ d) →
      (∀ x, (X.filter fun U => x ∈ U).card ≤ d^e) →
      ∃ (M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)), ∃ D F,
        Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
          X R.neighborhoods O N (20*z) η b M D F ∧
        Boundary C G Q M (20*z) η ∧ Grouped B (C.support G Q degree) M D F b

variable {j e : ℕ} {z η b : ℝ}

set_option maxHeartbeats 1800000 in
include pads in
theorem conclude (virt : R.W = G.virt C.pads Q) (reg : ∀ x, G.deg x = d)
    (r : Ready N d) (bounds : G.PadBounds P N d)
    (ne : ∀ i, (P.part (P.opposite (C.head i))).Nonempty)
    (pos : 0 < z) (td : t ≤ d)
    (out : Outcome R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      R.neighborhoods R.regularSet t N j e z η b) :
    Conclusion R t j e z η b := by
  obtain ⟨k,O,h,run⟩ := out
  refine ⟨k,O,h,reserved_totals R h r.pos reg,?_⟩
  intro X xs xf
  obtain ⟨M,D,F,u⟩ := run X xs xf
  refine ⟨M,D,F,u,boundary R pads virt u r bounds reg td (by positivity),?_⟩
  exact grouped R u (fun i => left_pad B N i.val) (fun i => right_pad B N i.val) ne

end
end MultiTotal.Accounting
