import MultiPlacement.ParityUpperSize
import MultiPlacement.OffsetsNames

/-! Transfer the early estimate for each grouped ordinary core to
the final columns on the original vertices. A part with padding
instead admits the full palette. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E F I J : Type} {P : Parts I V} [Fintype V] [Fintype E] [DecidableEq V]
    (C : Grouping P J) (G : Graph V E) {N d r p : ℕ} (Q : G.PadGraphs C.pads N d)
    {κ δ : ℝ} {K : Graph V F} {M : K.Painting (Fin r ⊕ Fin p)}

local notation "H" => expanded C G Q
local notation "v" => orig C G N d
local notation "L" => Physical.A C G N d
local notation "R" => Physical.B C G N d

variable (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (Y : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E))
    (sub : ∀ c, Y c ⊆ reserved C G Q univ)
    (hit : ∀ x c, M.hit (.inl c) x ↔ (G.star (names C G Q (Y c)) x).Nonempty)
    (wrong : ∀ j, Physical.B C G N d j = ∅ →
      Shortcut.wrong (expanded C G Q) Y (Physical.A C G N d j) ≤
        (1.4+κ+4*δ)*Walk.width (Physical.A C G N d j) (Physical.B C G N d j))

include pads sub hit wrong

set_option maxHeartbeats 480000

theorem parity_grouped (i : I) (fixed : P.opposite i = i) (hi : i ∉ C.K) :
    ((Ordinary.columns (P.part i).card (M.coverage (P.part i))).card:ℝ) ≤
      (1.4+κ+4*δ)*(P.part i).card + p := by
  obtain ⟨j,hj⟩ := C.cover i hi
  have eq : C.head j = i := by
    rcases hj with hj | hj
    · exact hj.symm
    · exact (P.inv _).symm.trans ((congrArg P.opposite hj.symm).trans fixed)
  have left : L (.inl j) = (P.part i).map v := by
    change (P.part (C.head j)).map v = _
    rw [eq]
  have right : R (.inl j) = ∅ := by
    change (C.R j).map v = _
    rw [Grouping.R,eq,ite_eq_left fixed,map_empty]
  have old := wrong (.inl j) right
  rw [left,right,Walk.width,card_map,card_empty,Nat.cast_zero,max_eq_left (Nat.cast_nonneg _)] at old
  refine le_trans (parity_upper_count M (P.part i) H Y v ?_) (add_le_add old le_rfl)
  intro c
  exact off_coverage C G Q pads (Y c) (sub c) (M := M) _ (off_part C G i (.inl hi))
    (.inl c) (fun x => hit x c)

theorem parity_grouped_bound (fee : κ + 4*δ ≤ 1/20)
    (i : I) (fixed : P.opposite i = i) (hi : i ∉ C.K)
    (late : (p:ℝ) < ((P.part i).card:ℝ)/20) :
    ((Ordinary.columns (P.part i).card (M.coverage (P.part i))).card:ℝ) <
      1.5*(P.part i).card := by
  refine lt_of_le_of_lt (parity_grouped C G Q pads Y sub hit wrong i fixed hi) ?_
  linarith only [late,mul_le_mul_of_nonneg_right fee (Nat.cast_nonneg (α := ℝ) (P.part i).card)]

theorem parity_upper (fee : κ + 4*δ ≤ 1/20) (pal : r+p = d+2)
    (late : ∀ i ∉ C.K, (p:ℝ) < ((P.part i).card:ℝ)/20)
    (wide : ∀ i ∈ C.K, P.opposite i = i → d+2 < 2*(P.part i).card)
    (i : I) (fixed : P.opposite i = i) :
    (Ordinary.columns (P.part i).card (M.coverage (P.part i))).card ≤ 2*(P.part i).card := by
  by_cases h : i ∈ C.K
  · exact parity_automatic M _ (pal.trans_le (wide i h fixed).le)
  have old := parity_grouped_bound C G Q pads Y sub hit wrong fee i fixed h (late i h)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [old,Nat.cast_nonneg (α := ℝ) (P.part i).card]

end
end MultiTotal.Placement

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N m p : ℕ} {α : ℕ → ℝ} {β γ r a w : ℝ} (X : G.Extraction d n N m α r a β γ)
    (L : X.later.Tests) {c : Cutoffs N n}

theorem parity_late (parts : X.later.FixedPartBounds c L a w)
    (small : (p:ℝ) < w*d/4) (i : ↥X.A ⊕ X.later.idx) (hi : i ∉ (X.grouping L).K) :
    (p:ℝ) < (((X.later.hostParts L X.bound X.positive X.first).part i).card:ℝ)/20 := by
  cases i with
  | inl s => exact (hi (X.group_first L s)).elim
  | inr j =>
    change (p:ℝ) < (((X.later.absorb L).enlarged G d j).card:ℝ)/20
    linarith only [small,(parts j).1,Nat.cast_nonneg (α := ℝ) p]

end MultiTotal.Graph.Extraction
