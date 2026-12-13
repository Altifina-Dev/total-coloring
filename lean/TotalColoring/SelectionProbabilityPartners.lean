import TotalColoring.SelectionProbabilityRate

/-!
# Bad partners in the calibrated selection process

In each round a bad partner contributes at least the square of the
uniform vacancy lower bound divided by three to the absolute covariance
sum. The resulting cardinality bound is uniform in the colour, vertex
and round. At all other partners thinning attains the exact target.
-/

namespace TotalColoring.Selection.VacancyData

open Finset

noncomputable section

variable {P V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  [Fintype C] {R : ℕ} (D : VacancyData P V C R) {B : BitTable P R}

open scoped Classical in
/-- The bad set can change from one round to the next. -/
def bad (B : BitTable P R) (i : Fin R) (x : V) (c : C) :=
  D.real.filter (fun y => ¬D.process.good B i (D.graph.observed x c) (D.graph.observed y c))

theorem bad_sub (B : BitTable P R) (i : Fin R) (x : V) (c : C) :
    D.bad B i x c ⊆ D.real := by
  classical
  exact filter_subset _ _

def badFactor := 9216 * D.covarianceConstant / (D.epsilon * D.gamma) ^ 2

theorem bad_card (hB : D.process.recipe.calibrated B) (i : Fin R)
    (x : V) (hx : x ∈ D.real) (c : C) : ((D.bad B i x c).card : ℝ) / D.degree ≤
    D.badFactor := by
  classical
  let W := fun y => D.schedule.vacant i.val (D.graph.observed y c)
  let g := fun y => D.combined B i.val y c
  let joint := fun y => B.source.law.prob (fun z => W x z ∧ W y z)
  let l := D.epsilon * D.gamma / 32
  have hε := D.epsilon_pos
  have hγ := D.gamma_pos
  have hl : 0 ≤ l := by unfold l; positivity
  have low (v : V) (hv : v ∈ D.real) : l ≤ g v := by
    have h := (D.bounds hB i.isLt.le v hv c).joint
    exact h.1.trans h.2
  have hsum : ∑ _y ∈ D.bad B i x c, l ^ 2 / 3 ≤ D.rowCov B i.val x c := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun y => |joint y - g x * g y|)
      (D.bad_sub B i x c) (fun _ _ _ => abs_nonneg _))
    apply sum_le_sum
    intro y hy
    obtain ⟨hy, hbad⟩ := mem_filter.mp hy
    change ¬ 2 / 3 * (g x * g y) ≤ joint y at hbad
    have hg := mul_le_mul (low x hx) (low y hy) hl (hl.trans (low x hx))
    linarith only [hg, lt_of_not_ge hbad, neg_le_abs (joint y - g x * g y)]
  rw [sum_const, nsmul_eq_mul] at hsum
  have h := hsum.trans (D.bounds hB i.isLt.le x hx c).row
  unfold badFactor
  apply (div_le_div_iff₀ D.positive (by positivity)).mpr
  unfold l at h
  linarith only [h]

theorem good_off (B : BitTable P R) (i : Fin R) (x : V) (hx : x ∈ D.real) (c : C)
    (p : P) (hp : p ∈ D.graph.row x c)
    (ok : oppositeEnd D.a D.b x p ∉ D.bad B i x c) :
    D.process.good B i (D.process.left p) (D.process.right p) := by
  classical
  have hc : D.graph.colour p = c := (mem_filter.mp (mem_inter.mp hp).2).2
  have hx' : D.graph.watch D.real p x = D.graph.observed x c := by
    simp [Incidence.watch, hx, hc]
  have h (y : V) (hy : y ∉ D.bad B i x c) :
      D.process.good B i (D.graph.watch D.real p x) (D.graph.watch D.real p y) := by
    rw [hx']
    by_cases hr : y ∈ D.real
    · have he : D.graph.watch D.real p y = D.graph.observed y c := by
        simp [Incidence.watch, hr, hc]
      rw [he]
      exact of_not_not fun hbad => hy (mem_filter.mpr ⟨hr, hbad⟩)
    · rw [show D.graph.watch D.real p y = ∅ from ite_eq_right hr]
      exact D.process.good_empty B i _
  change D.process.good B i (D.graph.watch D.real p (D.a p)) (D.graph.watch D.real p (D.b p))
  by_cases ha : D.a p = x
  · rw [oppositeEnd, ite_eq_left ha] at ok
    rw [ha]
    exact h _ ok
  · have he : x ∈ D.graph.ends p := (mem_filter.mp (mem_inter.mp hp).1).2
    rw [D.ends, mem_insert, mem_singleton] at he
    rw [oppositeEnd, ite_eq_right ha] at ok
    rw [← he.resolve_left (Ne.symm ha), D.process.good_symm]
    exact h _ ok

open scoped Classical in
/-- A path with a real end can lose at most the target mass from the
rounds where its two endpoints fail the covariance test. -/
theorem selected_lower (hB : D.process.recipe.calibrated B) (steps : D.SmallSteps)
    (p : P) (hr : ∃ v ∈ D.graph.ends p, v ∈ D.real) :
    (∑ i ∈ univ.filter (fun i => D.process.good B i (D.process.left p) (D.process.right p)),
      D.sigma i) / D.degree * D.weight p ≤ D.selectedRate B p := by
  rw [D.selected_sum B p hr, div_mul_eq_mul_div, sum_mul, sum_div_const]
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := univ.filter
    (fun i => D.process.good B i (D.process.left p) (D.process.right p))) (D.accepted_nonneg B p))
  exact sum_le_sum (fun i hi => (D.accepted_exact hB steps p i (mem_filter.mp hi).2).ge)

end

end TotalColoring.Selection.VacancyData
