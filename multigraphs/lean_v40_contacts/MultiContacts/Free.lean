import MultiOdd.Criterion
import MultiContacts.FamilyEdges
import MultiContacts.Pad
import MultiContacts.Virtual
import MultiContacts.DiscardStar

/-! Every nonisolated live vertex outside the selected sets
is exterior or belongs to one of the retained padding regions. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {V E I J K : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j : ℕ} {θ θ₁ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "D" => reserved C G Q

variable {r late : ℕ} {t : ℝ} {Y Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}

local notation "L" => Residual.left C G Q Y₂

variable [DecidableRel G.underlying.Adj]

variable {small : I → Prop} {W : K → Finset ↥(vertices C G N d)} {i : K → I}
    (fam : Family G P (orig C G N d) t small d θ₁ W i)
    (h : Entry.Reserved R.frame O k N j z)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (loss : ∀ x, (((expanded C G Q).star (reserved C G Q O ∩
      (univ.biUnion Y ∪ univ.biUnion Y₂)) x).card:ℝ) ≤ 2*(d:ℝ)^((7:ℝ)/8))
    (virt : R.W = G.virt C.pads Q) (regularity : ∀ x, G.deg x = d)
    (bounds : G.PadBounds P N d) (large : 10 ≤ d)
    (cost : 4*(d:ℝ)^((7:ℝ)/8) + (a₁ p z+5) ≤ z*d/2)

local notation "F" => discard C G Q W Y₂

include fam h pads loss virt regularity bounds large cost

set_option maxHeartbeats 480000 in
theorem free (exterior : ∀ x, P.exterior x → ∀ l,
    θ₁*late/20 ≤ ((Odd.away M (W l) (v x) ∩ F).card:ℝ)) :
    ∀ x, ((M).star F x).Nonempty → x ∈ Odd.untouched W → x ∈ live C G N d → ∀ l,
      0.8*(k:ℝ) ≤ ((Odd.away M (W l) x ∩ F).card:ℝ) ∨
      θ₁*late/20 ≤ ((Odd.away M (W l) x ∩ F).card:ℝ) := by
  intro x hit outside vis l
  rcases live_cases C G x vis with ⟨a,fixed,hx⟩ | ⟨y,hy,rfl⟩
  · have kept : ¬ Dropped C G W a := by
      intro dropped
      have off : ∀ y, v y ≠ x := by
        rintro y rfl
        obtain ⟨u,hu⟩ := dropped.2
        simp only [Odd.untouched,mem_filter,mem_univ,true_and] at outside
        apply outside u
        rw [hu]
        exact mem_map.mpr ⟨_,(orig_padRegion C G a y).mp hx,rfl⟩
      exact hit.ne_empty (discard_aux C G Q W Y₂ a dropped x hx off)
    exact .inl (virtual_away R h virt pads regularity bounds large cost a fixed x hx (loss x)
      (W l) (pad_apart C G W a fixed kept l (i l) (fam.part l)) (discard_keep C G Q W Y₂ a kept))
  · exact .inr (exterior y hy l)

end
end MultiTotal.Contacts
