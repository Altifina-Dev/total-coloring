import MultiContacts.Raw
import MultiRows.Paired

/-! Transfer the reserve comparison for each heavy contact class
from the compressed graph to the actual edge names. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z τ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "D" => reserved C G Q

def ShoreLabels (τ : ℝ) : Prop :=
  ∀ x : V, P.exterior x → ∀ i, τ*d/100 ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x →
    ∃ a : Fin p, ∀ e, R.plan.lab (B.project (.inl x)) e a = true ↔ toward C G Q x (P.part i) e

set_option maxHeartbeats 1500000 in
theorem toward_class (labels : ShoreLabels R τ)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i)) (x : V)
    (hx : P.exterior x) (i : I) (big : τ*d/100 ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x) :
    ∃ a : Fin p, ∀ U, (((M).star (D U) (v x)).filter fun e =>
      (M).other (v x) e ∈ (P.part i).map v).card = R.plan.cl U (B.project (.inl x)) a := by
  obtain ⟨a,lab⟩ := labels x hx i big
  refine ⟨a,fun U => ?_⟩
  rw [toward_star C G Q x hx U (P.part i) pads,
    Rows.star_live B Q reg _ pads _ (exterior_live C G N d x hx),orig_val,Plan.cl]
  apply congrArg Finset.card
  ext e
  simp only [mem_filter,Graph.mem_star,lab]
  tauto

set_option maxHeartbeats 1500000 in
theorem toward_split (h : Entry.Reserved R.frame O k N j z) (labels : ShoreLabels R τ)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i)) (x : V)
    (hx : P.exterior x) (i : I) (big : τ*d/100 ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x) :
    |((((M).star (D O) (v x)).filter fun e => (M).other (v x) e ∈ (P.part i).map v).card : ℝ) -
        (k:ℝ)/d*G.edgeTo (P.part i) x| ≤ a₁ p z+5 := by
  obtain ⟨a,counts⟩ := toward_class R labels pads x hx i big
  rw [← toward_all C G Q x hx (P.part i) pads,counts O,counts univ]
  apply h.classes _ _ a
  simpa only [Setup.regularSet,mem_union,orig_val] using
    (R.regular_iff _).mpr (Physical.regular B N (v x) (exterior_live C G N d x hx))

end
end MultiTotal.Contacts
