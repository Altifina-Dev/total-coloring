import MultiPlacement.Choose
import MultiPlacement.Combine

/-! The matching classes used for the residual graph give one
painting with the balancing, parity and exterior conclusions. -/

namespace MultiTotal.Placement

open TotalColoring.Extraction
open Contacts
open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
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

variable {small : I → Prop}

local notation "T" => vertices C G N d
local notation "S" => live C G N d

variable {b κ δ q w ν : ℝ} {Z : Finset V} {H : Finset (Finset V)}
    {U₀ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}
    {paint : ↥(vertices C G N d) → Option (Fin r)}

open Accounting

variable [Fintype I]

variable {σ : ℝ} {a n : ℕ}

set_option maxHeartbeats 2000000 in
theorem combined (h : Entry.Reserved R.frame O k N j z)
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
    (done : Shortcut.Early M (D O) U₀ (Physical.A C G N d) (Physical.B C G N d)
      (Physical.layout B Q) S G.underlying Z H v d b (10^8) κ δ q ((w^2)^2) ν Y Y₂ paint)
    (sub : ∀ c, Y₂ c ⊆ D univ)
    (two : ∀ x ∈ S, paint x = none → ((M).star L x).card = late - 2)
    (hc : First.Contacts G.underlying d σ Z H) (width : ∀ U ∈ H, U.card ≤ 2*d)
    (scale : TotalColoring.Kempe.Scale late d a n (w^2) ν q)
    (out : ∀ x ∈ Z, P.exterior x) (lp : 2 ≤ late) :
    Combined G P small (fun c => names C G Q (Y₂ c)) (names C G Q L) Z H d late
      (fixedScale μ) θ₁ θ₂ (Side.limit d (20*z) η) q ν (paint ∘ v) := by
  obtain ⟨K,fin,i,picks,all,col⟩ := choose_family R h pads virt regularity bounds labels
    budget size rem sc localScale few power pal mass cost tiny geo nonempty done sub
  have initial : Early G P (fun c => names C G Q (Y₂ c)) (names C G Q L)
      Z H d late q ((w^2)^2) ν (paint ∘ v) :=
    early C G Q pads (p := late) done sub two
  have dp := lt_of_lt_of_le (by decide : 0 < 10) budget.large
  refine initial.combine i ?_ dp hc width scale nonempty geo budget.tp picks ?_ out lp
  · convert col using 1
    funext l
    ext x
    simp only [mem_union]
  · intro j hj
    obtain ⟨l,hl⟩ := all j hj
    refine ⟨l,?_⟩
    ext x
    have mem := Finset.ext_iff.mp hl x
    simp only [mem_union] at mem ⊢
    exact mem

end
end MultiTotal.Placement
