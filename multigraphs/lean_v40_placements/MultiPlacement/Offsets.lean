import MultiPlacement.OffsetsNames
import MultiPlacement.OffsetsOrient
import MultiDivision.Labels

/-! The early discrepancies of each bipartite core are the offsets
of the joined painting on its original shores. The sign depends
on the order of the shores. The three absolute estimates do not. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host Physical Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N r p : ℕ} {θ b g κ δ q ε ν : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)
    [DecidableEq (G.padHost C.pads Q).EdgeType] [DecidableRel G.underlying.Adj]
    {O : Finset ↥(G.activePad P C.K C.opp Q)} {Z : Finset V} {L : Finset (Finset V)}
    {U Y Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}
    {paint : ↥(vertices C G N d) → Option (Fin r)}
    {D : Finset E} {M : (G.spanning D).Painting (Fin p)}
    {A' : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)} {f : ↥Z → Fin r ⊕ Fin p}

local notation "H" => expanded C G Q
local notation "v" => orig C G N d

set_option maxHeartbeats 850000 in
theorem offsets (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (nonempty : ∀ i, (P.part i).Nonempty)
    (early : Shortcut.Early (H) (reserved C G Q O) U (Physical.A C G N d) (Physical.B C G N d)
      (layout B Q) (live C G N d) G.underlying Z L v d b g κ δ q ε ν Y Y₂ paint)
    (sub : ∀ c, Y₂ c ⊆ reserved C G Q univ)
    (joined : Bits.Joined G (G.keptEdges P) D (fun c => names C G Q (Y₂ c))
      G.underlying d q ν Z L (paint ∘ v) M A' f)
    (i : I) (pair : P.opposite i ≠ i) :
    OffsetBounds (fun c : Fin r => (A'.offset (P.part i) (P.part (P.opposite i))
      (((P.part i).card:ℤ)-(P.part (P.opposite i)).card) (.inl c) : ℝ))
      (decide (i ∉ C.K)) d (width (P.part i) (P.part (P.opposite i))) b g κ δ := by
  have eq (c : Fin r) := offset_eq C G Q pads (Y₂ c) (sub c) i pair
    (M := A') (.inl c) (fun x => joined.original x c)
  simp only [eq]
  refine orient_offsets C (H) Y₂ v nonempty ?_ i pair
  intro a hr
  refine ⟨?_,early.balance a hr,early.individual a hr⟩
  have total := early.total a hr
  rw [Fintype.card_fin] at total
  exact total

end
end MultiTotal.Placement
