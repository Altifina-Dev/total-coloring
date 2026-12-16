import MultiFixedTrade.Action
import MultiFixedTrade.Initial

/-! Simultaneous exchanges using the counts of the common
painting, for all orientations and all widths. -/

namespace MultiTotal.FixedTrade

open Finset Graph TotalColoring.Host Stage Trade Bits Walk Placement
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] {G : Graph V E} {P : Parts I V} {d r p : ℕ}
    {κ δ γ θ η b u q ν : ℝ} {a : Bool} {picked : I → Prop}
    {Z : Finset V} {L : Finset (Finset V)} {U : Fin r → Finset E} {D : Finset E}
    [DecidableRel G.underlying.Adj] {paint : V → Option (Fin r)}
    {A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}
    {M : (G.spanning D).Painting (Fin p)} {f : ↥Z → Fin r ⊕ Fin p}

local notation "s" => (fun i => A.offset (P.part i) (P.part (P.opposite i)) (difference P i))
local notation "m" => (fun i => width (P.part i) (P.part (P.opposite i)))

variable [Fintype I] [Fintype V] [DecidableEq V] {μ : ℕ} {θ₁ t : ℝ} {small : I → Prop}
    {grouped : I → Bool}

local notation "pick" => Contacts.Pick G P t small d θ₁

set_option maxHeartbeats 1300000 in
theorem adjusted (join : Joined G (G.keptEdges P) D U G.underlying d q ν Z L paint M A f)
    (late : Side.Estimates P pick M θ u) (spread : Spread P pick M)
    (sc : Attach.Scale p d θ γ η) (reg : ∀ x, G.deg x = d) (dp : 0 < d)
    (pal : r+p = d+2) (fee : κ+4*δ ≤ γ/10000) (tiny : b ≤ γ/10000) (pay : 4*η ≤ b)
    (den : ∀ i, P.opposite i ≠ i → density G P d i ≤ η)
    (old : ∀ i, P.opposite i ≠ i →
      OffsetBounds (Trade.early (s i)) (grouped i) d (m i) b (10^8) κ δ)
    (mu : G.mu ≤ μ) (nonempty : ∀ i, (P.part i).Nonempty)
    (out : ∀ x, P.exterior x ↔ x ∈ Z) (pd : p ≤ d) (short : θ₁ < 1)
    (bp : 0 ≤ b) (room : ((μ:ℝ)+1)*b ≤ θ*γ) (error : 2 + (d:ℝ)^((9:ℝ)/10)/γ ≤ b*d)
    (feed : ∀ i, small i → P.opposite i ≠ i → ∀ x, P.exterior x →
      (1-θ₁/2)*d ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x →
      Trade.Supply (G.spanning (G.keptEdges P)) A (P.part i) (P.part (P.opposite i)) x
        p d θ γ b) :
    (∀ i, P.opposite i ≠ i → Wide (finalPart (s i)) d (m i) b κ δ) ∧
    ∃ N, Adjusted P Z small d θ t A N := by
  have pos (i : I) : 0 < m i :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr (nonempty i))) (le_max_left _ _)
  have init (i) (pair : P.opposite i ≠ i) :=
    initial join late spread sc reg dp pal fee tiny pay den i pair (pos i) (old i pair)
  refine ⟨fun i pair => (init i pair).1,adjust reg mu dp nonempty out sc pal short bp
    room error ?_ ?_⟩
  · intro i sm pair x hx many
    refine feed i sm pair x hx (many.trans_eq ?_)
    apply congrArg (fun T => G.edgeTo T x)
    ext y
    simp only [mem_union]
  · intro i pair
    exact ⟨Wide.low sc (pos i) pd (old i pair) (init i pair).1,(init i pair).2⟩

end
end MultiTotal.FixedTrade
