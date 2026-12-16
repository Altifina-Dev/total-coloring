import MultiContacts.Costs
import MultiContacts.Trace

/-! A vertex dominating a paired core has enough remaining
incidences to both parts for the later color exchanges. -/

namespace MultiTotal.Contacts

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

omit [Fintype V] [DecidableEq E] in
theorem dominant_parts (geo : G.SmallBounds P small d θ₁ η)
    (x : V) (hx : P.exterior x) (i : I) (sm : small i) (pair : P.opposite i ≠ i)
    (many : (1-θ₁/2)*d ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x) :
    2*(θ₁/4)*d ≤ G.edgeTo (P.part i) x ∧ 2*(θ₁/4)*d ≤ G.edgeTo (P.part (P.opposite i)) x := by
  have eq : G.edgeTo (P.part i ∪ P.part (P.opposite i)) x =
      G.edgeTo (P.part i) x + G.edgeTo (P.part (P.opposite i)) x :=
    sum_union (P.disjoint _ _ (Ne.symm pair))
  constructor
  · linarith only [geo.exterior _ (geo.paired _ sm) x hx,many,eq]
  · linarith only [geo.exterior _ sm x hx,many,eq]

set_option maxHeartbeats 420000 in
theorem dominant (h : Entry.Reserved R.frame O k N j z) (labels : ShoreLabels R (θ₁*(20*z)))
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (geo : G.SmallBounds P small d θ₁ η) (budget : Costs p μ d z θ₁)
    (size : (late:ℝ) ≤ 2*(20*z)*d)
    (x : V) (hx : P.exterior x) (i : I) (sm : small i) (pair : P.opposite i ≠ i)
    (many : (1-θ₁/2)*d ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x)
    (loss : (((M).star (D O ∩ (univ.biUnion Y ∪ univ.biUnion Y₂)) (v x)).card:ℝ) ≤
      2*(d:ℝ)^((7:ℝ)/8)) :
    ∀ a, a = i ∨ a = P.opposite i → θ₁*late/20 ≤ (((M).star L (v x)).filter fun e =>
      (M).other (v x) e ∈ (P.part a).map v).card := by
  intro a side
  obtain ⟨le,ri⟩ := dominant_parts geo x hx i sm pair many
  have large : 2*(θ₁/4)*d ≤ G.edgeTo (P.part a) x := by
    rcases side with rfl | rfl
    · exact le
    · exact ri
  have dp : 0 < d := lt_of_lt_of_le (by decide : 0 < 10) budget.large
  refine le_trans (le_of_eq ?_) (survive R h labels pads x hx a large budget.dom loss
    (div_pos budget.tp (by norm_num)) dp size budget.trade)
  ring

end
end MultiTotal.Contacts
