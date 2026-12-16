import MultiContacts.Inputs

/-! Assemble the selected family on the actual uncolored edges
and color the resulting graph as in Lemma 14.8. -/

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

local notation "F" => discard C G Q W Y₂
local notation "T" => vertices C G N d
local notation "S" => live C G N d

variable {b κ δ q w ν : ℝ} {Z : Finset V} {H : Finset (Finset V)}
    {U₀ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}
    {paint : ↥(vertices C G N d) → Option (Fin r)}

open Accounting

variable [Fintype K]

set_option maxHeartbeats 850000 in
theorem assemble (fam : Family G P v (fixedScale μ) small d θ₁ W i)
    (h : Entry.Reserved R.frame O k N j z)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (virt : R.W = G.virt C.pads Q) (regularity : ∀ x, G.deg x = d)
    (bounds : G.PadBounds P N d) (labels : ShoreLabels R (θ₁*(20*z)))
    (budget : Costs p μ d z θ₁) (size : (late:ℝ) ≤ 2*(20*z)*d)
    (rem : Residual.Remaining M L (D O ∩ L) (Residual.regularSet C G N d) S
      late d μ k R.frame.n R.frame.g)
    (sc : FinalStep.Scale μ late d θ₂ θ₁ (20*z) k)
    (localScale : Attach.Scale late d θ₂ (20*z) η)
    (few : late ≤ R.frame.n)
    (power : (μ:ℝ) ≤ R.frame.g*k - 1 - 6*(d:ℝ)^((7:ℝ)/8))
    (pal : r+late = d+2) (mass : 4*η ≤ b)
    (cost : κ+4*δ ≤ (20*z)/10000) (tiny : b ≤ (20*z)/10000)
    (geo : G.SmallBounds P small d θ₁ η) (nonempty : ∀ i, (P.part i).Nonempty)
    (early : Shortcut.Early M (D O) U₀ (Physical.A C G N d) (Physical.B C G N d)
      (layout B Q) S G.underlying Z H v d b (10^8) κ δ q ((w^2)^2) ν Y Y₂ paint)
    (sub : ∀ c, Y₂ c ⊆ D univ) :
    Replacement.Colored ((M).spanning F) W late θ₂ ∧
    ∃ c : (M).EdgeType → Fin late, ∀ x, Set.InjOn c ((M).star F x) := by
  obtain ⟨⟨U,A,before⟩,bal⟩ := inputs R fam h pads virt regularity bounds labels budget size
    rem sc localScale few power pal mass cost tiny geo nonempty early sub
  have cap : 2*θ₁*d ≤ (late:ℝ)/200 := by linarith only [budget.size,localScale.pal]
  have parts (l : K) := selected_branch C G Q W Y₂ pads l (i l) (fam.part l)
    geo cap (fam.picked l).1 (bal _ (fam.picked l).1)
  have done := before.attach fun l => (parts l).ready localScale
  obtain ⟨c,ok⟩ := done.original
  exact ⟨done,_,Attach.extend_proper M F c ⟨0,localScale.positive⟩ ok⟩

end
end MultiTotal.Contacts
