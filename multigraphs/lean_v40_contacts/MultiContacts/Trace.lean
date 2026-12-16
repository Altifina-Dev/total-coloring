import MultiContacts.Labels
import MultiContacts.Budget
import MultiResidual.TraceLive

/-! Retain the reserved edges from an exterior vertex to one part.
Only the loss at this vertex needs to be charged. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j : ℕ} {θ z τ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "D" => reserved C G Q

variable {r late : ℕ} {t : ℝ} {Y Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}

local notation "L" => Residual.left C G Q Y₂

set_option maxHeartbeats 1800000 in
omit [Fintype J] in
include B reg in
theorem contact_trace (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (x : V) (hx : P.exterior x) (S : Finset V)
    (loss : (((M).star (D O ∩ (univ.biUnion Y ∪ univ.biUnion Y₂)) (v x)).card:ℝ) ≤
      2*(d:ℝ)^((7:ℝ)/8)) :
    ((((M).star (D O) (v x)).filter fun e => (M).other (v x) e ∈ S.map v).card : ℝ) ≤
    (((M).star L (v x)).filter fun e => (M).other (v x) e ∈ S.map v).card +
      2*(d:ℝ)^((7:ℝ)/8) := by
  have vis := exterior_live C G N d x hx
  have step := Residual.trace_live_sub B Q reg O pads
    (filter_subset (toward C G Q x S) O) (v x) vis loss
  rw [toward_star C G Q x hx O S pads,Rows.star_live B Q reg _ pads _ vis]
  refine step.trans (add_le_add ?_ le_rfl)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  obtain ⟨mem,inc⟩ := (M).mem_star.mp he
  have star : e ∈ (M).star (D (O.filter (toward C G Q x S))) (v x) := (M).mem_star.mpr ⟨(mem_inter.mp mem).1,inc⟩
  rw [← toward_star C G Q x hx O S pads] at star
  exact mem_filter.mpr ⟨(M).mem_star.mpr ⟨(mem_inter.mp mem).2,inc⟩,(mem_filter.mp star).2⟩

set_option maxHeartbeats 1700000 in
theorem survive (h : Entry.Reserved R.frame O k N j z) (labels : ShoreLabels R τ)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (x : V) (hx : P.exterior x) (i : I)
    (many : 2*t*d ≤ G.edgeTo (P.part i) x) (test : τ/100 ≤ 2*t)
    (loss : (((M).star (D O ∩ (univ.biUnion Y ∪ univ.biUnion Y₂)) (v x)).card:ℝ) ≤
      2*(d:ℝ)^((7:ℝ)/8))
    (tp : 0 < t) (dp : 0 < d) (size : (late:ℝ) ≤ 2*(20*z)*d)
    (cost : 2*t+(a₁ p z+5) + 2*(d:ℝ)^((7:ℝ)/8) ≤ t*(20*z)*d/10) :
    t*late/5 ≤ (((M).star L (v x)).filter fun e =>
      (M).other (v x) e ∈ (P.part i).map v).card := by
  have large : τ*d/100 ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x := by
    refine le_trans ?_ (many.trans (G.edgeTo_mono subset_union_left x))
    linarith only [mul_le_mul_of_nonneg_right test (Nat.cast_nonneg d)]
  have split := toward_split R h labels pads x hx i large
  have near : |(k:ℝ)-5*z*d| ≤ 1 := h.near
  apply contact_lower tp (Nat.cast_pos.mpr dp) (Nat.cast_nonneg k) ?_ many size cost ?_
    (contact_trace (B := B) (reg := reg) pads x hx _ loss)
  · linarith only [(abs_le.mp near).1]
  · linarith only [(abs_le.mp split).1]

end
end MultiTotal.Contacts
