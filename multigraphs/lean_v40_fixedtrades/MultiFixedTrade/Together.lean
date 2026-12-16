import MultiFixedTrade.Report
import MultiFixedTrade.Supply
import MultiFixedTrade.GeometryBase
import MultiPlacement.Theorem
import MultiPlacement.ParityUpper
import MultiPlacement.Offsets

/-! On the residual graph, balance the palette and then perform
the trades without changing any exterior label. -/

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



local notation "pick" => Contacts.Pick G P (fixedScale μ) small d θ₁
local notation "U" => (fun c => names C G Q (Y₂ c))
local notation "D₀" => names C G Q L

set_option maxHeartbeats 2300000 in
theorem together (h : Entry.Reserved R.frame O k N j z)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (regularity : ∀ x, G.deg x = d) (mu : G.mu ≤ μ)
    (labels : ShoreLabels R (θ₁*(20*z)))
    (num : Numeric p μ N d r late k z θ₁ θ₂ R.frame.g b η κ δ)
    (geo : Geometry C G small Z H d late μ θ₁ η b w)
    (cap : ∀ j w, ((B.shore (C.Aux G N d) j w).card:ℝ) ≤ b*d)
    (done : Shortcut.Early M (D O) U₀ (Physical.A C G N d) (Physical.B C G N d)
      (Physical.layout B Q) S G.underlying Z H v d b (10^8) κ δ q ((w^2)^2) ν Y Y₂ paint)
    (sub : ∀ c, Y₂ c ⊆ D univ)
    (input : Combined G P small U D₀ Z H d late (fixedScale μ) θ₁ θ₂
      (Side.limit d (20*z) η) q ν (paint ∘ v)) :
    ∃ (Y' : (G.spanning D₀).Painting (Fin late))
      (A A' : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin late))
      (f : ↥Z → Fin r ⊕ Fin late),
      Bits.Joined G (G.keptEdges P) D₀ U G.underlying d q ν Z H (paint ∘ v) Y' A f ∧
      Coverage C G pick A d b (20*z) η ∧
      Report C G small Z f d (fixedScale μ) θ₂ b A A' := by
  obtain ⟨Y',A,f,join,vis,side,spread⟩ := input
  have one (c : Fin r) : G.Matching (U c) := names_matching C G Q (done.matchings c)
  have old := counts B Q pads cap done
  have cov := coverage join one side spread old num.localScale num.pal
  have feed := supply R h labels pads geo.geo num.budget num.size done.reserve num.rate join
    geo.few (cov.cap num.localScale geo.geo num.limit)
  have ord := parity_upper C G Q pads Y₂ sub join.original done.parity num.fee
    num.pal geo.late geo.order
  have signed := offsets B Q pads geo.nonempty done sub join
  obtain ⟨A',all⟩ := report num join side spread cov regularity mu geo.nonempty geo.out
    geo.density geo.lower signed feed ord vis
  exact ⟨Y',A,A',f,join,cov,all⟩

end
end MultiTotal.FixedTrade
