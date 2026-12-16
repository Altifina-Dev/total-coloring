import MultiContacts.Discard
import MultiContacts.Actual
import MultiContacts.Branch

/-! Any remaining edge at a selected part is one of the
original kept names. The same holds for grouped parts. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J K : Type} {P : Parts I V} [Fintype V] [Fintype E]
    [DecidableEq V] (C : Grouping P J) (G : Graph V E) {N d r : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "T" => vertices C G N d
local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "O" => reserved C G Q (base C G Q)

variable (W : K → Finset ↥(vertices C G N d))
    [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E))

local notation "D" => discard C G Q W Y₂

set_option maxHeartbeats 420000 in
theorem selected_old (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (l : K) (i : I) (atPart : W l = (P.part i ∪ P.part (P.opposite i)).map v)
    (x : V) (hx : x ∈ P.part i ∪ P.part (P.opposite i)) :
    (M).star D (v x) ⊆ O := by
  by_cases mem : v x ∈ Regions.ordinary C G N d
  · obtain ⟨j,hj,hxj⟩ := (Regions.orig_ordinary C G x).mp mem
    have fixed : P.opposite j = j := (mem_filter.mp hj).2
    have eq : i = j := by
      rcases mem_union.mp hx with a | b
      · exact P.unique a hxj
      · exact P.inv.injective ((P.unique b hxj).trans fixed.symm)
    subst i
    let a : ↥C.K := ⟨j,(mem_filter.mp hj).1⟩
    have gone : Dropped C G W a := by
      rw [fixed,union_idempotent] at atPart
      exact ⟨Subtype.ext fixed,l,atPart⟩
    rw [discard_selected C G Q W Y₂ a gone _ ((orig_padRegion C G a x).mpr hxj)]
    exact fun _ h => (mem_inter.mp ((M).mem_star.mp h).1).1
  exact off_base C G Q pads x mem D ((discard_sub C G Q W Y₂).trans sdiff_subset)

variable {p : ℕ} {θ η : ℝ} {small : I → Prop}

open MultiTotal.Group

set_option maxHeartbeats 450000 in
theorem selected_branch (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (l : K) (i : I) (atPart : W l = (P.part i ∪ P.part (P.opposite i)).map v)
    (geo : G.SmallBounds P small d θ η) (size : 2*θ*d ≤ (p:ℝ)/200) (sm : small i)
    (paired : P.opposite i ≠ i → ((((P.part i).card:ℤ)-(P.part (P.opposite i)).card).natAbs:ℝ) ≤
      2*η*d ∧ 100 * |signedLate p (incidences M D ((P.part i).map v))
        (incidences M D ((P.part (P.opposite i)).map v))
        (((P.part i).card:ℤ)-(P.part (P.opposite i)).card)| ≤ p) :
    Replacement.Branch M D (W l) p d η := by
  have names := selected_old C G Q W Y₂ pads l i atPart
  rw [atPart]
  refine branch M D v geo size i sm ?_ ?_ paired
  · intro x hx
    refine le_trans (card_le_card ?_) (base_limit C G Q x)
    exact fun e he => (M).mem_star.mpr ⟨names x hx he,((M).mem_star.mp he).2⟩
  · intro fixed
    exact internal_empty C G Q i fixed D (fun x hx => names x (mem_union_left _ hx))

end
end MultiTotal.Contacts
