import TotalColoring.SelectionProbability

/-!
# Selection of a path across rounds

The initial increment and the later step-size bound imply that the
trial rates of all conflicting paths sum to at most one hundredth.
For every path with a real end the events of acceptance in different
rounds are disjoint.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

theorem earlier_all (R : ℕ) : earlier R R = univ := by
  ext i
  simp [earlier]

theorem sum_div_const {A : Type*} (S : Finset A) (f : A → ℝ) (d : ℝ) :
    (∑ i ∈ S, f i) / d = ∑ i ∈ S, f i / d := by
  simp only [div_eq_mul_inv, sum_mul]

namespace VacancyData

variable {P V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  [Fintype C] {R : ℕ} (D : VacancyData P V C R) {B : BitTable P R}

/-- The first increment is already fixed by the vacancy data. -/
def SmallSteps : Prop :=
  ∀ i : Fin R, i.val ≠ 0 → D.sigma i ≤ (D.epsilon * D.gamma) ^ 2 / 10000000

def acceptedRate (B : BitTable P R) (p : P) (i : Fin R) :=
  B.source.law.prob (fun x => D.process.tests.accepted R i.val x p)

def selectedRate (B : BitTable P R) (p : P) :=
  B.source.law.prob (fun x => D.schedule.selected R x p)

theorem accepted_nonneg (B : BitTable P R) (p : P) (i : Fin R) :
    0 ≤ D.acceptedRate B p i := B.source.law.prob_nonneg _

theorem selected_nonneg (B : BitTable P R) (p : P) :
    0 ≤ D.selectedRate B p := B.source.law.prob_nonneg _

theorem lower_watch (hB : D.process.recipe.calibrated B) (p : P) (i : Fin R) (v : V) :
    D.epsilon * D.gamma / 32 ≤ D.process.vacancy B (D.graph.watch D.real p v) i :=
  D.graph.watch_lower D.real D.closedOn B (D.previous hB le_rfl) D.small p v i
    (mem_filter.mpr ⟨mem_univ _, i.isLt⟩)

theorem rate_each (hB : D.process.recipe.calibrated B) (steps : D.SmallSteps)
    (p : P) (i : Fin R) : B.rate p i ≤ D.weight p / (500 * D.degree) := by
  by_cases hi : i.val = 0
  · have he : i = D.first := Fin.ext (hi.trans D.first_index.symm)
    subst i
    exact (D.process.initial_rate hB D.first_index D.first_size D.degree_ge D.weights p).le
  have hw := (D.weights p).1
  have hd := D.positive
  have hε := D.epsilon_pos
  have hγ := D.gamma_pos
  rw [D.trial_formula hB]
  refine le_trans (rate_bound hε hγ hd (D.inc i).1 hw
    (D.lower_watch hB p i (D.a p)) (D.lower_watch hB p i (D.b p))) ?_
  refine (mul_le_mul_of_nonneg_left (steps i hi) (by positivity)).trans ?_
  field_simp
  linarith only [hw]

theorem conflict_load (hB : D.process.recipe.calibrated B) (steps : D.SmallSteps)
    (p : P) (i : Fin R) :
    ∑ q ∈ (D.process.tests.tested p).erase p, B.rate q i ≤ 1 / 100 := by
  have h := D.graph.tested_weight D.real D.degree_ge D.colours D.size D.weight
    (fun q => (D.weights q).1) D.rows p
  have hsum : ∑ q ∈ (D.process.tests.tested p).erase p, D.weight q ≤ 2 * (2 * D.degree + 1) :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun q _ _ => (D.weights q).1)).trans h
  refine le_trans (sum_le_sum (fun q _ => D.rate_each hB steps q i)) ?_
  rw [← sum_div_const]
  apply (div_le_iff₀ (by linarith only [D.degree_ge] : 0 < 500 * D.degree)).mpr
  linarith only [hsum, D.degree_ge]

theorem accepted_exact (hB : D.process.recipe.calibrated B) (steps : D.SmallSteps)
    (p : P) (i : Fin R)
    (ok : D.process.good B i (D.process.left p) (D.process.right p)) :
    D.acceptedRate B p i = D.sigma i * D.weight p / D.degree := by
  have hε := D.epsilon_pos
  have hγ := D.gamma_pos
  have hpos : 0 < D.epsilon * D.gamma / 32 := by positivity
  exact D.process.selection_exact hB p i ((D.conflict_load hB steps p i).trans (by norm_num))
    D.positive (div_nonneg (mul_nonneg (D.inc i).1 (D.weights p).1) D.positive.le)
    (hpos.trans_le (D.lower_watch hB p i (D.a p)))
    (hpos.trans_le (D.lower_watch hB p i (D.b p))) (D.trial_formula hB p i) ok

theorem selected_sum (B : BitTable P R) (p : P)
    (hr : ∃ v ∈ D.graph.ends p, v ∈ D.real) :
    D.selectedRate B p = ∑ i, D.acceptedRate B p i := by
  have h := D.process.tests.selected_prob_eq B.source.law le_rfl p
    (D.graph.self_tested D.real p hr)
  rw [earlier_all] at h
  exact h

theorem selected_upper (hB : D.process.recipe.calibrated B) (p : P) :
    D.selectedRate B p ≤ (∑ i, D.sigma i) / D.degree * D.weight p := by
  have h := D.process.selected_bound hB le_rfl (fun i => (D.inc i).1)
    (fun q => (D.weights q).1) D.positive p
  rw [timeSum, earlier_all] at h
  exact h

theorem selected_exact (hB : D.process.recipe.calibrated B) (steps : D.SmallSteps)
    (p : P) (hr : ∃ v ∈ D.graph.ends p, v ∈ D.real)
    (ok : ∀ i, D.process.good B i (D.process.left p) (D.process.right p)) :
    D.selectedRate B p = (∑ i, D.sigma i) / D.degree * D.weight p := by
  rw [D.selected_sum B p hr]
  simp_rw [fun i => D.accepted_exact hB steps p i (ok i)]
  rw [← sum_div_const, ← sum_mul, div_mul_eq_mul_div]

/-- At a leaf the vacancy indicator is identically one. -/
theorem leaf_exact (hB : D.process.recipe.calibrated B) (steps : D.SmallSteps)
    (p : P) (hr : ∃ v ∈ D.graph.ends p, v ∈ D.real)
    (leaf : D.a p ∉ D.real ∨ D.b p ∉ D.real) :
    D.selectedRate B p = (∑ i, D.sigma i) / D.degree * D.weight p := by
  apply D.selected_exact hB steps p hr
  intro i
  rcases leaf with h | h
  · have he : D.process.left p = ∅ := ite_eq_right h
    rw [he, D.process.good_symm]
    exact D.process.good_empty B i _
  · have he : D.process.right p = ∅ := ite_eq_right h
    rw [he]
    exact D.process.good_empty B i _

end VacancyData

end

end TotalColoring.Selection
