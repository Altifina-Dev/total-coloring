import TotalColoring.SelectionVacancyData

/-!
# Vacancy induction for the calibrated process

Start with deterministic incidence and paired-path data. At time n the
selection caps and first-round saving give both marginal bounds. The
vacancy bounds strictly before n suffice to estimate the opening rates
and hence the covariance at n. The product estimate therefore closes
the induction for every prefix on the same record law.
-/

namespace TotalColoring.Selection.VacancyData

open Finset

noncomputable section

variable {P V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  [Fintype C] {R n : ℕ} (D : VacancyData P V C R) {B : BitTable P R}

def budgetConstant := lambdaBeta D.epsilon D.gamma

def covarianceConstant := lambdaSeven R D.budgetConstant

/-- Vacancy and dependence at one vertex in one colour. -/
structure Bounds (B : BitTable P R) (n : ℕ) (x : V) (c : C) : Prop where
  vertex : D.epsilon / 8 ≤ 1 - timeSum D.sigma n * Fintype.card C / D.degree ∧
    1 - timeSum D.sigma n * Fintype.card C / D.degree ≤ D.vertex B n x
  colour : max (1 - timeSum D.sigma n) D.gamma / 2 ≤ D.colour B n x c
  product : |D.combined B n x c - D.vertex B n x * D.colour B n x c| ≤
    D.covarianceConstant / D.degree
  row : D.rowCov B n x c ≤ 3 * D.covarianceConstant * D.degree
  joint : D.epsilon * D.gamma / 32 ≤
      D.vertex B n x * max (1 - timeSum D.sigma n) D.gamma / 4 ∧
    D.vertex B n x * max (1 - timeSum D.sigma n) D.gamma / 4 ≤ D.combined B n x c

theorem advance (hB : D.process.recipe.calibrated B) (hn : n ≤ R)
    (prev : D.graph.lowerBefore D.real D.closedOn B n D.epsilon D.gamma)
    (x : V) (hx : x ∈ D.real) (c : C) :
    D.Bounds B n x c := by
  have hn₂ : 2 ≤ D.degree := le_trans (by norm_num) D.degree_ge
  have hb := D.vertex_bound hB hn x
  have ha := D.colour_bound hB hn x hx c
  have h := D.graph.calibrated_covariance D.real D.closedOn D.a D.b D.ends hB hn
    D.epsilon_pos D.gamma_pos D.small D.degree_trial hn₂ D.colours D.size D.refl
    (fun i _ => D.inc i) (D.elapsed_two n) D.weights D.rows prev x c
  have hc : |D.combined B n x c - D.vertex B n x * D.colour B n x c| ≤
      D.covarianceConstant / D.degree := h.2.1
  refine ⟨hb, ha, hc, h.2.2, ?_⟩
  rw [mul_comm (D.vertex B n x) (D.colour B n x c)] at hc
  exact vacancy_product D.epsilon_pos.le D.gamma_pos.le ha (hb.1.trans hb.2) hc D.degree_cov

/-- No vacancy lower bound is assumed here. At step n the record
exchange argument needs only the times strictly before n. -/
theorem previous (hB : D.process.recipe.calibrated B) (hn : n ≤ R) :
    D.graph.lowerBefore D.real D.closedOn B n D.epsilon D.gamma := by
  induction n with
  | zero =>
    intro i hi
    exact False.elim (Nat.not_lt_zero _ (mem_filter.mp hi).2)
  | succ k ih =>
    have hk : k ≤ R := by omega
    have old := ih hk
    intro i hi x hx c
    have ht : i.val < k + 1 := (mem_filter.mp hi).2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with he | he
    · exact old i (mem_filter.mpr ⟨mem_univ _, he⟩) x hx c
    · rw [he]
      have h := (D.advance hB hk old x hx c).joint
      exact h.1.trans h.2

theorem bounds (hB : D.process.recipe.calibrated B) (hn : n ≤ R)
    (x : V) (hx : x ∈ D.real) (c : C) : D.Bounds B n x c :=
  D.advance hB hn (D.previous hB hn) x hx c

/-- After closing the induction the trial rates are unclipped and the
total opening estimate holds even in the final prefix. -/
theorem trial_bounds (hB : D.process.recipe.calibrated B) (hn : n ≤ R) (p : P) :
    B.source.openRate (D.process.tests.schedule R n) p ≤
      ∑ i ∈ earlier R n, B.rate p i ∧
    ∑ i ∈ earlier R n, B.rate p i ≤ D.budgetConstant * D.weight p / D.degree := by
  let data := D.graph.prefix_of_calibrated D.real D.closedOn D.a D.b D.ends hB
    D.epsilon_pos D.gamma_pos D.small D.degree_trial (fun i _ => D.inc i)
    (D.elapsed_two n) D.weights (D.previous hB hn)
  exact ⟨D.process.tests.prefix_rate B n p,
    B.prefix_budget data D.epsilon_pos D.gamma_pos D.positive p⟩

theorem trial_formula (hB : D.process.recipe.calibrated B) (p : P) (i : Fin R) :
    B.rate p i = trialRate D.degree (D.sigma i) (D.weight p)
      (D.process.vacancy B (D.process.left p) i)
      (D.process.vacancy B (D.process.right p) i) := by
  let data := D.graph.prefix_of_calibrated D.real D.closedOn D.a D.b D.ends hB
    D.epsilon_pos D.gamma_pos D.small D.degree_trial (fun j _ => D.inc j)
    (D.elapsed_two R) D.weights (D.previous hB le_rfl)
  exact data.rates p i (mem_filter.mpr ⟨mem_univ _, i.isLt⟩)

/-- One finite record law realizes all the vacancy estimates and trial
budgets simultaneously for every prefix. -/
theorem exists_process :
    ∃ B : BitTable P R, D.process.recipe.calibrated B ∧
      (∀ n ≤ R, ∀ x ∈ D.real, ∀ c, D.Bounds B n x c) ∧
      (∀ n ≤ R, ∀ p, B.source.openRate (D.process.tests.schedule R n) p ≤
        D.budgetConstant * D.weight p / D.degree) ∧
      (∀ p i, B.rate p i = trialRate D.degree (D.sigma i) (D.weight p)
        (D.process.vacancy B (D.process.left p) i)
        (D.process.vacancy B (D.process.right p) i)) := by
  obtain ⟨B, hB⟩ := D.process.exists_calibrated
  refine ⟨B, hB, fun _ hn => D.bounds hB hn, ?_, D.trial_formula hB⟩
  intro n hn p
  have h := D.trial_bounds hB hn p
  exact h.1.trans h.2

end

end TotalColoring.Selection.VacancyData
