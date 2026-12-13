import TotalColoring.ContactEstimate

/-! Charge a trial from either of its real ends. If both ends are
available, the combined vacancy denominator at the charged end
can be replaced with a vertex vacancy and the time factor. -/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}
    (j : Fin R) (c : C)

def stage := max (1 - timeSum W.sigma j.val) W.gamma

theorem stage_pos : 0 < W.stage j := lt_of_lt_of_le W.gamma_pos (le_max_right _ _)

private theorem ordered_rate (hB : W.process.recipe.calibrated B)
    (x : Z) (hx : x ∈ W.real) (p : P) (hp : p ∈ W.graph.row x c) :
    B.rate p j = trialRate W.degree (W.sigma j) (W.weight p)
      (W.combined B j.val x c)
      (W.process.vacancy B (W.graph.watch W.real p (oppositeEnd W.a W.b x p)) j) := by
  have hc : W.graph.colour p = c := (mem_filter.mp (mem_inter.mp hp).2).2
  have he : x ∈ W.graph.ends p := (mem_filter.mp (mem_inter.mp hp).1).2
  have eq : W.process.vacancy B (W.graph.watch W.real p x) j =
      W.combined B j.val x c := by
    rw [Incidence.watch, ite_eq_left hx, hc]
    rfl
  rw [W.trial_formula hB, ← eq]
  let g (v : Z) := W.process.vacancy B (W.graph.watch W.real p v) j
  change trialRate _ _ _ (g (W.a p)) (g (W.b p)) =
    trialRate _ _ _ (g x) (g (oppositeEnd W.a W.b x p))
  rw [W.ends, mem_insert, mem_singleton] at he
  by_cases ha : W.a p = x
  · rw [oppositeEnd, ite_eq_left ha, ha]
  · rw [oppositeEnd, ite_eq_right ha, ← he.resolve_left (Ne.symm ha), trialRate, trialRate,
      mul_right_comm W.degree]

private theorem partner_factor (z : Run P R) (p : P)
    (hc : W.graph.colour p = c) (ok : W.process.tests.eligible j z p)
    (y : Z) (hy : y ∈ W.graph.ends p) :
    W.secondFactor B j c y z = 1 / W.process.vacancy B (W.graph.watch W.real p y) j := by
  by_cases hr : y ∈ W.real
  · have vac := (W.graph.available_iff W.real W.closedOn R R j.val p z).mp ok y hy hr
    rw [hc] at vac
    change W.schedule.vacant j.val (W.graph.observed y c) z at vac
    rw [secondFactor, ite_eq_left hr, ite_eq_left vac, Incidence.watch, ite_eq_left hr, hc]
    rfl
  · have empty : W.schedule.vacant j.val ∅ = fun _ => True := by
      funext a
      simp [Schedule.vacant]
    rw [secondFactor, ite_eq_right hr, Incidence.watch, ite_eq_right hr]
    change 1 = 1 / B.source.law.prob (W.schedule.vacant j.val ∅)
    rw [empty, Law.prob_true, div_one]

theorem rate_factor (hB : W.process.recipe.calibrated B) (z : Run P R)
    (x : Z) (hx : x ∈ W.real) (p : P) (hp : p ∈ W.graph.row x c)
    (u : ℝ) (hu : 0 ≤ u) :
    B.rate p j * (if W.process.tests.eligible j z p then u else 0) ≤
      8 * W.sigma j * (u * W.weight p * (W.firstFactor B j x z *
        W.secondFactor B j c (oppositeEnd W.a W.b x p) z) / W.degree) / W.stage j := by
  have ep := W.epsilon_pos
  have gp := W.gamma_pos
  have dp := W.positive
  have lp := W.stage_pos j
  have sn := (W.inc j).1
  have wn := (W.weights p).1
  have low := W.bounds hB j.isLt.le x hx c
  have bp : 0 < W.vertex B j.val x :=
    lt_of_lt_of_le (by positivity) (low.vertex.1.trans low.vertex.2)
  let y := oppositeEnd W.a W.b x p
  have nn : 0 ≤ W.secondFactor B j c y z := by
    unfold secondFactor
    split
    · rename_i h
      have l := (W.bounds hB j.isLt.le y h c).joint
      have : 0 < W.combined B j.val y c := lt_of_lt_of_le (by positivity) (l.1.trans l.2)
      split <;> positivity
    · exact zero_le_one
  by_cases ok : W.process.tests.eligible j z p
  · have hc : W.graph.colour p = c := (mem_filter.mp (mem_inter.mp hp).2).2
    have he : x ∈ W.graph.ends p := (mem_filter.mp (mem_inter.mp hp).1).2
    have hy : y ∈ W.graph.ends p := by
      rw [W.ends]
      unfold y oppositeEnd
      split <;> simp
    have vac := (W.graph.available_iff W.real W.closedOn R R j.val p z).mp ok x he hx
    have vx : W.schedule.vacant j.val (W.graph.incident x) z :=
      fun q hq => vac q (mem_union_left _ hq)
    have inv : 1 / W.combined B j.val x c ≤ 4 * (1 / W.vertex B j.val x) / W.stage j := by
      refine (div_le_div_of_nonneg_left zero_le_one
        (show 0 < W.vertex B j.val x * W.stage j / 4 by positivity) low.joint.2).trans_eq ?_
      ring
    let r := 2 * W.sigma j * W.weight p * u * W.secondFactor B j c y z / W.degree
    have rn : 0 ≤ r := by unfold r; positivity
    rw [ite_eq_left ok, W.ordered_rate j c hB x hx p hp, firstFactor, ite_eq_left vx]
    calc
      _ = r * (1 / W.combined B j.val x c) := by
        unfold r trialRate
        rw [W.partner_factor j c z p hc ok y hy]
        unfold y
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left inv rn).trans_eq (by unfold r y; ring)
  · rw [ite_eq_right ok, mul_zero]
    have first : 0 ≤ W.firstFactor B j x z := by unfold firstFactor; split <;> positivity
    exact div_nonneg (mul_nonneg (by positivity) (div_nonneg
      (mul_nonneg (by positivity) (mul_nonneg first nn)) dp.le)) lp.le

end
end TotalColoring.Selection.VacancyData
