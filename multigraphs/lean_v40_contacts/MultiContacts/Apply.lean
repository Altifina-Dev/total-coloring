import MultiResidual.Projection
import MultiContacts.Free
import MultiContacts.Prepare
import MultiContacts.Costs

/-! The retained family meets the incidence and boundary tests
on the restricted graph of actual remaining names. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {V E I J K : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j : ℕ} {θ θ₁ z θ₂ η : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "D" => reserved C G Q

variable {r late : ℕ} {Y Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}

local notation "L" => Residual.left C G Q Y₂

variable [DecidableRel G.underlying.Adj]

variable {small : I → Prop} {W : K → Finset ↥(vertices C G N d)} {i : K → I}
    (fam : Family G P (orig C G N d) (fixedScale μ) small d θ₁ W i)
    (h : Entry.Reserved R.frame O k N j z)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (loss : ∀ x, (((expanded C G Q).star (reserved C G Q O ∩
      (univ.biUnion Y ∪ univ.biUnion Y₂)) x).card:ℝ) ≤ 2*(d:ℝ)^((7:ℝ)/8))
    (virt : R.W = G.virt C.pads Q) (regularity : ∀ x, G.deg x = d)
    (bounds : G.PadBounds P N d)

local notation "F" => discard C G Q W Y₂
local notation "T" => vertices C G N d

include fam h pads loss virt regularity bounds

set_option maxHeartbeats 510000 in
theorem applicable (labels : ShoreLabels R (θ₁*(20*z))) (budget : Costs p μ d z θ₁)
    (size : (late:ℝ) ≤ 2*(20*z)*d)
    (rem : Residual.Remaining M L (D O ∩ L) (Residual.regularSet C G N d) (live C G N d)
      late d μ k R.frame.n R.frame.g)
    (sc : FinalStep.Scale μ late d θ₂ θ₁ (20*z) k)
    (localScale : Attach.Scale late d θ₂ (20*z) η)
    (few : late ≤ R.frame.n)
    (power : (μ:ℝ) ≤ R.frame.g*k - 1 - 6*(d:ℝ)^((7:ℝ)/8)) :
    ∃ (U : Finset ↥T) (A : Finset ↥F),
      Replacement.Before ((M).spanning F) U A W late d μ k R.frame.n R.frame.g θ₂ θ₁ (20*z) := by
  have keep (x : V) (hx : P.exterior x) : (M).star L (v x) ⊆ F := by
    rw [← discard_exterior C G Q W Y₂ x hx]
    exact filter_subset _ _
  have dp : 0 < d := lt_of_lt_of_le (by decide : 0 < 10) budget.large
  have many := family_boundary R fam h labels pads loss dp size F keep budget.test budget.rate
    budget.boundary
  have ext := family_exterior R fam h labels pads loss dp size F keep budget.zp budget.tp
    budget.tl budget.exterior
  have avoid := free R fam h pads loss virt regularity bounds budget.large budget.virtual ext
  exact Replacement.prepare rem (discard_sub C G Q W Y₂) sc localScale fam.apart many avoid few power

end
end MultiTotal.Contacts
