import MultiPlacement.CountsNames
import MultiPlacement.CountsBounds
import MultiPhysical.Sizes

/-! Transfer the per-color and total bounds of the early switches to
the original named matchings. The grouped estimate is first stated
with the actual shore size, allowing a different cap for each type. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host Physical MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N r : ℕ} {θ b : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)
    [DecidableEq (G.padHost C.pads Q).EdgeType] [DecidableRel G.underlying.Adj]
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (cap : ∀ j w, ((B.shore (C.Aux G N d) j w).card:ℝ) ≤ b*d)
    {R : Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}
    {U Y M : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}
    {Z : Finset V} {L : Finset (Finset V)} {η g κ δ q ε ν : ℝ}
    {paint : ↥(vertices C G N d) → Option (Fin r)}
    (done : Shortcut.Early (expanded C G Q) R U (Physical.A C G N d) (Physical.B C G N d)
      (layout B Q) (live C G N d) G.underlying Z L (orig C G N d)
      d η g κ δ q ε ν Y M paint)

local notation "F" => names C G Q
local notation "D" => layout B Q

include pads done

set_option maxHeartbeats 550000 in
theorem count_each (i : Index C) (c : Fin r) :
    (incidences G (F (M c)) (part C i):ℝ) ≤
      3*(d:ℝ)^((7:ℝ)/8) + ((D).kind i).cap r d ((D).beta i) := by
  rw [← layout_count Q B pads _ (done.matchings c)]
  simpa only [Fintype.card_fin] using done.each i c

theorem grouped_shore (j : J) (w : Bool) (c : Fin r) :
    (incidences G (F (M c)) (part C (.inl (j,w))):ℝ) ≤
      3*(d:ℝ)^((7:ℝ)/8) + (B.shore (C.Aux G N d) j w).card :=
  count_each B Q pads done (.inl (j,w)) c

theorem count_pad (i : C.K) (c : Fin r) :
    (incidences G (F (M c)) (P.part i.val):ℝ) ≤ 3*(d:ℝ)^((7:ℝ)/8) +
      (if C.pads.opposite i = i then Shortcut.PartType.ordinary else .paired).cap
        r d (Stage.density G P d i.val) := by
  rw [← weight_density C G d i]
  exact count_each B Q pads done (.inr i) c

set_option maxHeartbeats 550000 in
theorem count_total (i : C.K) :
    |(∑ c, (incidences G (F (M c)) (P.part i.val):ℝ)) -
      r*Stage.density G P d i.val*d| ≤ (d:ℝ)^((19:ℝ)/10) := by
  have pad : ((D).kind (.inr i)).ungrouped := by
    change (if C.pads.opposite i = i then Shortcut.PartType.ordinary else .paired).ungrouped
    split <;> trivial
  have total := done.all (.inr i) pad
  have eq (c) := layout_count Q B pads _ (done.matchings c) (.inr i)
  simp only [eq,Fintype.card_fin] at total
  rw [← weight_density C G d i]
  exact total

include cap in
set_option maxHeartbeats 550000 in
theorem counts : Counts C G (fun c => F (M c)) d b := by
  constructor
  · intro i hi c
    obtain ⟨j,w,eq⟩ := grouped_index C i hi
    rw [← eq]
    exact (grouped_shore B Q pads done j w c).trans (add_le_add le_rfl (cap j w))
  · intro i hi fixed c
    let a : C.K := ⟨i,hi⟩
    have same : C.pads.opposite a = a := Subtype.ext fixed
    have le := count_pad B Q pads done a c
    rw [ite_eq_left same] at le
    exact le
  · intro i hi pair c
    let a : C.K := ⟨i,hi⟩
    have ne : C.pads.opposite a ≠ a := fun e => pair (congrArg Subtype.val e)
    have le := count_pad B Q pads done a c
    rw [ite_eq_right ne] at le
    exact le
  · exact fun i hi => count_total B Q pads done ⟨i,hi⟩

end
end MultiTotal.Placement
