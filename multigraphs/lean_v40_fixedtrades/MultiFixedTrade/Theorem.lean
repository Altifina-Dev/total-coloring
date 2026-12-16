import MultiFixedTrade.Together

/-! The data from the early construction suffice for balancing
and the exchanges. The original early matchings are retained for
the estimates on individual types. -/

namespace MultiTotal.FixedTrade

open Placement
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



variable {a n : ℕ}

set_option maxHeartbeats 1600000 in
def Painted (small : I → Prop) (Z : Finset V) (H : Finset (Finset V)) (r late : ℕ)
    (θ₁ θ₂ z b η κ δ q w ν : ℝ) : Prop :=
  ∃ (O : Finset ↥(G.activePad P C.K C.opp Q))
    (U₀ Y Y₂ : Fin r → Finset (M).EdgeType) (paint : ↥T → Option (Fin r)),
    Shortcut.Early M (D O) U₀ (Physical.A C G N d) (Physical.B C G N d)
      (Physical.layout B Q) S G.underlying Z H v d b (10^8) κ δ q ((w^2)^2) ν Y Y₂ paint ∧
    (∀ c, Y₂ c ⊆ D univ) ∧
    ∃ (Y' : (G.spanning (names C G Q (Residual.left C G Q Y₂))).Painting (Fin late))
      (A A' : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin late))
      (f : ↥Z → Fin r ⊕ Fin late),
      Bits.Joined G (G.keptEdges P) (names C G Q (Residual.left C G Q Y₂))
        (fun c => names C G Q (Y₂ c)) G.underlying d q ν Z H (paint ∘ v) Y' A f ∧
      Coverage C G (Contacts.Pick G P (fixedScale μ) small d θ₁) A d b (20*z) η ∧
      Report C G small Z f d (fixedScale μ) θ₂ b A A'

set_option maxHeartbeats 3700000 in
theorem painted (res : Residual.Late R Z H r late j z b κ δ q w ν)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (virt : R.W = G.virt C.pads Q) (regularity : ∀ x, G.deg x = d) (mu : G.mu ≤ μ)
    (bounds : G.PadBounds P N d) (labels : ShoreLabels R (θ₁*(20*z)))
    (size : R.frame.n = N*d)
    (num : ∀ k : ℕ, |(k:ℝ)-5*z*d| ≤ 1 → Numeric p μ N d r late k z θ₁ θ₂ R.frame.g b η κ δ)
    (geo : Geometry C G small Z H d late μ θ₁ η b w)
    (cap : ∀ j w, ((B.shore (C.Aux G N d) j w).card:ℝ) ≤ b*d)
    (scale : TotalColoring.Kempe.Scale late d a n (w^2) ν q) :
    Painted (B := B) (Q := Q) small Z H r late θ₁ θ₂ z b η κ δ q w ν := by
  obtain ⟨k,O,h,_,U₀,Y,Y₂,paint,done,sub,rem,two⟩ := res
  have n₀ := num k h.near
  have few : late ≤ R.frame.n := size.symm ▸ n₀.few
  have input := combined R h pads virt regularity bounds labels n₀.budget n₀.size rem
    n₀.sc n₀.localScale few n₀.power n₀.pal n₀.mass n₀.cost n₀.tiny geo.geo geo.nonempty
    done sub two geo.contacts geo.two scale (fun x hx => (geo.out x).mpr hx) n₀.pp
  exact ⟨O,U₀,Y,Y₂,paint,done,sub,together R h pads regularity mu labels n₀ geo cap done sub input⟩

end
end MultiTotal.FixedTrade
