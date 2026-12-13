import TotalColoring.SelectionProbabilityPartners

/-!
# The final selection bound at a real vertex

For every nonmissing colour, restrict the current round to paths that
avoid the bad partners of this round. Sum their exact acceptance rates,
then sum across disjoint rounds for each path. The endpoint mass loss
depends on the uniform partner bound and does not grow with the number
of rounds.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  [Fintype C] {R : ℕ}

theorem Incidence.sum_rows (I : Incidence P V C) (x : V) (f : P → ℝ) :
    ∑ c, ∑ p ∈ I.row x c, f p = ∑ p ∈ I.incident x, f p := by
  have he (c : C) : I.row x c = (I.incident x).filter (fun p => I.colour p = c) := by
    ext p
    simp [row, family]
  simp_rw [he, sum_filter]
  rw [sum_comm]
  simp

namespace MenuData

variable (D : MenuData P V C) (T : D.Parameters R) {B : BitTable P R}
  (hB : (D.toVacancyData T).process.recipe.calibrated B)
  (steps : (D.toVacancyData T).SmallSteps)
  (simple : ∀ p, D.full p ≠ 0 → D.a p ≠ D.b p)

def loss := D.tau + ((D.toVacancyData T).badFactor + 1) * D.tau₁

def missedAt (x : V) := univ.filter (fun c => x ∈ D.missed c)

include hB steps simple in
theorem accepted_row (i : Fin R) (x : V) (hx : x ∈ D.real) (c : C) (hc : x ∉ D.missed c) :
    T.sigma i / D.degree * (1 - D.loss T) ≤
      ∑ p ∈ D.graph.row x c, (D.toVacancyData T).acceptedRate B p i := by
  let A := D.toVacancyData T
  let bad := A.bad B i x c
  let S := D.avoid x c bad
  have hmass : 1 - D.loss T ≤ ∑ p ∈ S, D.weight p := by
    refine le_trans ?_ (D.partner_mass simple x hx c hc bad (A.bad_sub B i x c))
    have hcard : (bad.card : ℝ) / D.degree ≤ A.badFactor := A.bad_card hB i x hx c
    change 1 - (D.tau + (A.badFactor + 1) * D.tau₁) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hcard D.tau₁_nonneg]
  have sub : S ⊆ D.graph.row x c := filter_subset _ _
  calc
    _ ≤ T.sigma i / D.degree * ∑ p ∈ S, D.weight p :=
      mul_le_mul_of_nonneg_left hmass (div_nonneg (T.inc i).1 A.positive.le)
    _ = ∑ p ∈ S, A.acceptedRate B p i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      have h := A.good_off B i x hx c p (sub hp) (mem_filter.mp hp).2
      rw [div_mul_eq_mul_div]
      exact (A.accepted_exact hB steps p i h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => A.accepted_nonneg B p i)

include hB steps simple in
theorem selected_row (x : V) (hx : x ∈ D.real) (c : C) (hc : x ∉ D.missed c) :
    (∑ i, T.sigma i) / D.degree * (1 - D.loss T) ≤
      ∑ p ∈ D.graph.row x c, (D.toVacancyData T).selectedRate B p := by
  rw [sum_div_const, sum_mul]
  refine le_trans (sum_le_sum (fun i _ => D.accepted_row T hB steps simple i x hx c hc)) ?_
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  exact ((D.toVacancyData T).selected_sum B p ⟨x, (mem_filter.mp (mem_inter.mp hp).1).2, hx⟩).ge

include hB steps simple in
theorem selected_incident (x : V) (hx : x ∈ D.real) :
    ((∑ i, T.sigma i) * (Fintype.card C : ℝ) / D.degree -
      (∑ i, T.sigma i) * (D.missedAt x).card / D.degree) * (1 - D.loss T) ≤
      ∑ p ∈ D.graph.incident x, (D.toVacancyData T).selectedRate B p := by
  let A := D.toVacancyData T
  let good := univ \ D.missedAt x
  have count : (good.card : ℝ) + (D.missedAt x).card = Fintype.card C := by
    have hc : good.card + (D.missedAt x).card = Fintype.card C := by
      rw [← card_univ]
      exact card_sdiff_add_card_eq_card (subset_univ _)
    exact_mod_cast hc
  rw [← D.graph.sum_rows]
  calc
    _ = ∑ _c ∈ good, (∑ i, T.sigma i) / D.degree * (1 - D.loss T) := by
      rw [sum_const, nsmul_eq_mul, ← count]
      ring
    _ ≤ ∑ c ∈ good, ∑ p ∈ D.graph.row x c, A.selectedRate B p := by
      apply sum_le_sum
      intro c hc
      have hm : x ∉ D.missed c := fun h =>
        (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact D.selected_row T hB steps simple x hx c hm
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => sum_nonneg fun p _ => A.selected_nonneg B p)

include hB steps simple in
/-- The missed-colour budget can be taken as twice the inverse fifth
root of the degree. Only the displayed numerical comparison is used. -/
theorem selected_vertex (htau : 0 ≤ D.tau)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / D.degree = 1 - T.epsilon / 8)
    (x : V) (hx : x ∈ D.real) {err : ℝ}
    (miss : (∑ i, T.sigma i) * (D.missedAt x).card / D.degree ≤ err) :
    1 - T.epsilon / 8 - D.tau - ((D.toVacancyData T).badFactor + 1) * D.tau₁ - err ≤
      ∑ p ∈ D.graph.incident x, (D.toVacancyData T).selectedRate B p := by
  have hτ := D.tau₁_nonneg
  have hl : 0 ≤ D.loss T := by
    unfold loss VacancyData.badFactor VacancyData.covarianceConstant
      VacancyData.budgetConstant lambdaSeven lambdaBeta
    positivity
  have htime := sum_nonneg (s := univ) (fun i _ => (T.inc i).1)
  have he : 0 ≤ (∑ i, T.sigma i) * (D.missedAt x).card / D.degree :=
    div_nonneg (mul_nonneg htime (Nat.cast_nonneg _)) (D.toVacancyData T).positive.le
  refine le_trans ?_ (D.selected_incident T hB steps simple x hx)
  rw [endtime]
  have hε := T.epsilon_pos
  have h := mul_nonneg (add_nonneg (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 8)) he) hl
  unfold loss at h ⊢
  linarith only [miss, h]

end MenuData

end

end TotalColoring.Selection
