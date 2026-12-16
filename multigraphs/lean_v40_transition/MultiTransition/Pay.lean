import MultiTransition.UnitCost
import MultiTransition.Accumulate

/-! A common local error and a signed drift pay for the four
kinds of count changes during selection at any admissible stage. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

open Real Filter TotalColoring.Round

private theorem signed_cost {d N t : ℕ} {δ η : ℝ} (q : ℕ) (np : 0 < N) (dp : 0 < d)
    (pos : 0 < δ) (en : 0 ≤ η) (room : δ*d/3 ≤ (t:ℝ)) :
    2*η*q/N ≤ signedFee N d q δ η*t := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left room
    (show 0 ≤ signedFee N d q δ η by unfold signedFee; positivity))
  unfold signedFee
  field_simp
  ring

set_option maxHeartbeats 600000 in
theorem payment (p j N : ℕ) {z δ η : ℝ} (np : 0 < N) (zp : 0 < z)
    (pos : 0 < δ) (en : 0 ≤ η) :
    ∀ᶠ d : ℕ in atTop, ∀ k q g : ℕ, k ≤ 2*stageCount d → δ*d/3 ≤ ((g-q:ℕ):ℝ) →
      Payment p j k N d q g z η (localFee d) (signedFee N d q δ η) := by
  have an := (Plan.cost_pos p zp).le
  have tn : 0 ≤ trimCost p j z := by unfold trimCost; positivity
  filter_upwards [unit_cost pos (by positivity : 0 < 34+(a₁ p z+1)),
    unit_cost pos (by positivity : 0 < 176*((j:ℝ)+1)+(trimCost p j z+2)),
    unit_cost pos (by positivity : 0 < 7*sqrt N+4),stage_terms,eventually_ge_atTop 1]
    with d localPay cutPay massPay terms one
  intro k q g low room
  obtain ⟨floor,cmp,logOne,stages⟩ := terms
  let L := (log d)^6 * eighth d
  have enn := zero_le_one.trans (floor.trans cmp)
  have above : eighth d ≤ L := le_mul_of_one_le_left enn logOne
  have over := cmp.trans above
  have big := floor.trans over
  have an' := le_mul_of_one_le_right (show 0 ≤ a₁ p z+1 by positivity) big
  have point : 34*err d + (a₁ p z+1) ≤ localFee d*((g-q:ℕ):ℝ) := by
    refine le_trans ?_ (localPay _ room)
    change _ ≤ (34+(a₁ p z+1))*L
    linarith only [over,an']
  refine ⟨by unfold signedFee; positivity,?_,?_,?_,?_⟩
  · linarith only [point,floor]
  · have cost := signed_cost q np (show 0 < d from one) pos en room
    linarith only [cost,point]
  · refine le_trans ?_ (cutPay _ room)
    have kbound : (k:ℝ) ≤ 4*(log d)^6 := by
      have count : (k:ℝ) ≤ 2*stageCount d := by exact_mod_cast low
      linarith only [count,stages]
    have prod : (k:ℝ)*err d ≤ 4*L :=
      (mul_le_mul kbound cmp (zero_le_one.trans floor) (by positivity)).trans_eq (by unfold L; ring)
    have jcost := mul_le_mul_of_nonneg_right prod (show 0 ≤ (j:ℝ)+1 by positivity)
    have tcost := le_mul_of_one_le_right (show 0 ≤ trimCost p j z+2 by positivity) big
    change cutCost p j k d z ≤ (176*((j:ℝ)+1)+(trimCost p j z+2))*L
    unfold cutCost
    linarith only [jcost,tcost]
  · refine le_trans ?_ (massPay _ room)
    change _ ≤ (7*sqrt N+4)*L
    linarith only [mul_le_mul_of_nonneg_left above (sqrt_nonneg (N:ℝ)),over,big]


end
end MultiTotal.Transition
