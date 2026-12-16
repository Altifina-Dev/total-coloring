import MultiFixedTrade.Rich

/-! A dominated bipartite core supplies two sets of eligible
edges with their colors in the joined painting. -/

namespace MultiTotal.FixedTrade

open Contacts Placement
open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j : ℕ} {θ θ₁ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "D" => reserved C G Q

variable {r late : ℕ} {η : ℝ} {Y Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}

local notation "L" => Residual.left C G Q Y₂

variable {small : I → Prop}

variable [DecidableRel G.underlying.Adj] {θ₂ q ν : ℝ} {Z : Finset V}
    {H : Finset (Finset V)} {paint : ↥(vertices C G N d) → Option (Fin r)}
    {f : ↥Z → Fin r ⊕ Fin late}

set_option maxHeartbeats 850000 in
theorem dominant_rich (h : Entry.Reserved R.frame O k N j z) (labels : ShoreLabels R (θ₁*(20*z)))
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (geo : G.SmallBounds P small d θ₁ η) (budget : Costs p μ d z θ₁)
    (size : (late:ℝ) ≤ 2*(20*z)*d)
    (x : V) (hx : P.exterior x) (i : I) (sm : small i) (pair : P.opposite i ≠ i)
    (many : (1-θ₁/2)*d ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x)
    (loss : (((M).star (D O ∩ (univ.biUnion Y ∪ univ.biUnion Y₂)) (v x)).card:ℝ) ≤
      2*(d:ℝ)^((7:ℝ)/8))
    (rate : 10^5*θ₂ ≤ θ₁)
    {A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin late)}
    {N₀ : (G.spanning (names C G Q L)).Painting (Fin late)}
    (join : Bits.Joined G (G.keptEdges P) (names C G Q L) (fun c => names C G Q (Y₂ c))
      G.underlying d q ν Z H (paint ∘ v) N₀ A f) :
    Trade.rich A (P.part i) x late θ₂ ∧ Trade.rich A (P.part (P.opposite i)) x late θ₂ := by
  have large := dominant R h labels pads geo budget size x hx i sm pair many loss
  have low : 5000*θ₂*late ≤ θ₁*late/20 := by
    linarith only [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α := ℝ) late)]
  exact ⟨rich C G Q pads L sdiff_subset join x hx _ (low.trans (large _ (.inl rfl))),
    rich C G Q pads L sdiff_subset join x hx _ (low.trans (large _ (.inr rfl)))⟩

end
end MultiTotal.FixedTrade
