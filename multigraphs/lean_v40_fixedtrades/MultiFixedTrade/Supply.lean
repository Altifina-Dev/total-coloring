import MultiFixedTrade.Dominated
import MultiInc.Absorbed
import MultiContacts.Pick

/-! The two sets of eligible names and the initial coverage
bounds supply the edges used in the simultaneous exchange. -/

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

variable {b : ℝ}

set_option maxHeartbeats 850000 in
theorem supply (h : Entry.Reserved R.frame O k N j z) (labels : ShoreLabels R (θ₁*(20*z)))
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (geo : G.SmallBounds P small d θ₁ η) (budget : Costs p μ d z θ₁)
    (size : (late:ℝ) ≤ 2*(20*z)*d)
    (loss : ∀ y, (((M).star (D O ∩ (univ.biUnion Y ∪ univ.biUnion Y₂)) y).card:ℝ) ≤
      2*(d:ℝ)^((7:ℝ)/8))
    (rate : 10^5*θ₂ ≤ θ₁)
    {A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin late)}
    {N₀ : (G.spanning (names C G Q L)).Painting (Fin late)}
    (join : Bits.Joined G (G.keptEdges P) (names C G Q L) (fun c => names C G Q (Y₂ c))
      G.underlying d q ν Z H (paint ∘ v) N₀ A f)
    (few : ∀ i, small i → ∃ U : Finset V, (U.card:ℝ) ≤ b*d ∧
      ∀ y ∈ P.part i, y ∉ U → ((G.star (G.keptEdges P) y).card:ℝ) ≤ b*d)
    (cap : ∀ i, small i → ¬Pick G P (fixedScale μ) small d θ₁ i →
      ∀ l, (A.coverage (P.part i) (.inr l):ℝ) ≤ b*d + 2 + (d:ℝ)^((9:ℝ)/10)/(20*z))
    (i : I) (sm : small i) (pair : P.opposite i ≠ i) (x : V) (hx : P.exterior x)
    (many : (1-θ₁/2)*d ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x) :
    Trade.Supply (G.spanning (G.keptEdges P)) A (P.part i) (P.part (P.opposite i)) x
      late d θ₂ (20*z) b := by
  obtain ⟨le,ri⟩ := dominant_rich R h labels pads geo budget size x hx i sm pair many
    (loss _) rate join
  refine ⟨le,ri,?_,cap _ (geo.paired _ sm) ?_⟩
  · obtain ⟨U,sz,rest⟩ := few i sm
    exact ⟨U,sz,fun y hy out => (Nat.cast_le.mpr (Trade.late_hits A y)).trans (rest y hy out)⟩
  · intro hp
    have old := hp.opposite geo
    rw [P.inv] at old
    refine many.not_gt (lt_of_eq_of_lt ?_ (old.2.2 x hx))
    apply congrArg (fun T => G.edgeTo T x)
    ext y
    simp only [mem_union]

end
end MultiTotal.FixedTrade
