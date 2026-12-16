import MultiFixedColor.TypedBase
import MultiFixedColor.TypedShore
import MultiFixedTrade.Action
import MultiGrouped.Extract
import MultiInc.Typed

/-! The two shores of an untested core have the same type.
Apply its density bound on both sides before transferring the
individual representative count to the joined painting. -/

namespace MultiTotal.FixedColor

open Finset Graph Graph.Selection TotalColoring.Host Physical FixedTrade Placement
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    [DecidableEq V] [DecidableEq E] {d n N J μ r p : ℕ} {α q : ℕ → ℝ} {β ρ σ a : ℝ}
    (X : G.Extraction d n N J α σ a β ρ) (c : Cutoffs N n)
    {θ θ₁ θ₂ γ b η g κ δ w ε ν : ℝ} {Z : Finset V} {H : Finset (Finset V)}
    {D : Finset E} {Y' : (G.spanning D).Painting (Fin p)} {f : ↥Z → Fin r ⊕ Fin p}

local notation "T" => X.later.tests c
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "C" => X.grouping (T)
local notation "v" => orig (C) G N d

set_option maxHeartbeats 2300000 in
theorem typed (B : Packing (C) G μ d θ) (Q : G.PadGraphs (C).pads N d)
    [DecidableEq (G.padHost (C).pads Q).EdgeType]
    (pads : ∀ i, PadSpec N d (G.padDemand (C).pads N d i) (Q i))
    {R : Finset (expanded (C) G Q).EdgeType}
    {U Y Y₂ : Fin r → Finset (expanded (C) G Q).EdgeType}
    {paint : ↥(vertices (C) G N d) → Option (Fin r)}
    {M M' : (G.spanning (G.keptEdges (P))).Painting (Fin r ⊕ Fin p)}
    (done : Shortcut.Early (expanded (C) G Q) R U (Physical.A (C) G N d)
      (Physical.B (C) G N d) (Physical.layout B Q) (live (C) G N d)
      G.underlying Z H v d b g κ δ w ε ν Y Y₂ paint)
    (joined : Bits.Joined G (G.keptEdges (P)) D (fun u => names (C) G Q (Y₂ u))
      G.underlying d w ν Z H (paint ∘ v) Y' M f)
    (cov : Coverage (C) G (Contacts.Pick G (P) (fixedScale μ) (X.smallPart c) d θ₁) M d b γ η)
    (adj : Adjusted (P) Z (X.smallPart c) d θ₂ (fixedScale μ) M M')
    (scales : ∀ j, 3 ≤ j → j ≤ J → TypedScale N μ d θ γ (α j) (q j))
    (reg : ∀ x, G.deg x = d) (late : Attach.Scale p d θ₂ γ η) (enough : d ≤ 2*r)
    (i : X.later.idx) (skip : ¬ (T).test i.val.1) (l : Fin r ⊕ Fin p) :
    (M'.coverage ((P).part (.inr i)) l:ℝ) ≤ q (X.later.data i.val.1).j*d := by
  obtain ⟨_,den⟩ := X.typed_density c reg i skip
  have len := (X.later.data i.val.1).typed.length
  have sc := scales _ (len.1.trans len.2.1) (X.later.data i.val.1).index
  refine typed_base cov adj.penalty sc X.positive late.gp late.gl late.pal enough
    (.inr i) (fun h => skip h.1.1) den ?_ l
  intro hi u
  have skip' : ¬ (T).test (X.later.pair i).val.1 := by rw [X.later.pair_core]; exact skip
  have other := (X.typed_density c reg (X.later.pair i) skip').2
  rw [X.later.pair_core] at other
  obtain ⟨j,s,eq,cap⟩ := typed_index B ((C).Aux G N d) sc X.positive (.inr i) hi den other
  have one (k : Fin r) : G.Matching (names (C) G Q (Y₂ k)) :=
    names_matching (C) G Q (done.matchings k)
  rw [joined_count joined one,← eq]
  exact (grouped_shore B Q pads done j s u).trans (add_le_add le_rfl cap)

end
end MultiTotal.FixedColor
