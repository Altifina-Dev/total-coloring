import TotalColoring.SelectionVacancySaving

/-!
# Data for the vacancy induction

The graph, weights and increments satisfy numerical and incidence
conditions. A high-degree neighbourhood in each colour must supply an
admissible menu of path pairs. The data prescribe no probabilities of
survival, selection or vacancy.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

/-- Sufficient deterministic inputs for the vacancy estimates of Section 8. -/
structure VacancyData (P V C : Type*) [Fintype P] [DecidableEq P] [DecidableEq V]
    [DecidableEq C] [Fintype C] (R : ℕ) where
  graph : Incidence P V C
  real : Finset V
  closedOn : graph.closedOn real
  refl : ∀ x ∈ real, x ∈ graph.closed x
  a : P → V
  b : P → V
  ends : ∀ p, graph.ends p = {a p, b p}
  degree : ℝ
  beta : ℝ
  epsilon : ℝ
  gamma : ℝ
  sigma : Fin R → ℝ
  weight : P → ℝ
  first : Fin R
  first_index : first.val = 0
  first_size : sigma first = 1 / 1000
  beta_pos : 0 < beta
  beta_le : beta ≤ 1
  epsilon_pos : 0 < epsilon
  gamma_pos : 0 < gamma
  gamma_eq : gamma = beta / 10000000000000
  small : epsilon * gamma ≤ 1
  degree_ge : 5 ≤ degree
  degree_trial : lambdaBeta epsilon gamma ≤ degree
  degree_mean : 1 / degree ≤ beta / 1000000000
  degree_cov : lambdaSeven R (lambdaBeta epsilon gamma) / degree ≤ epsilon * gamma / 32
  colours : (Fintype.card C : ℝ) ≤ degree
  size : ∀ x, ((graph.closed x).card : ℝ) ≤ degree + 1
  inc : ∀ i, 0 ≤ sigma i ∧ sigma i ≤ 1
  horizon : ∑ i, sigma i ≤ 1 + gamma
  budget : (∑ i, sigma i) * Fintype.card C / degree ≤ 1 - epsilon / 8
  weights : ∀ p, 0 ≤ weight p ∧ weight p ≤ 1
  rows : ∀ x c, ∑ p ∈ graph.row x c, weight p ≤ 1
  alternatives : ∀ x ∈ real, ∀ c,
    ((graph.closed x).card : ℝ) ≤ (1 - beta / 100) * degree + 1 ∨
    ∃ M : Menu (V × V) P,
      SavingMenu M (graph.tests real closedOn) (graph.nearby x c) weight beta degree

namespace VacancyData

variable {P V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  [Fintype C] {R n : ℕ} (D : VacancyData P V C R) {B : BitTable P R}

def process : Policy P R :=
  D.graph.policy D.real D.closedOn D.a D.b D.ends D.degree D.sigma D.weight

def schedule := D.process.tests.schedule R R

def vertex (B : BitTable P R) (n : ℕ) (x : V) :=
  B.source.law.prob (D.schedule.vacant n (D.graph.incident x))

def colour (B : BitTable P R) (n : ℕ) (x : V) (c : C) :=
  B.source.law.prob (D.schedule.vacant n (D.graph.nearby x c))

def combined (B : BitTable P R) (n : ℕ) (x : V) (c : C) :=
  B.source.law.prob (D.schedule.vacant n (D.graph.observed x c))

def rowCov (B : BitTable P R) (n : ℕ) (x : V) (c : C) :=
  ∑ y ∈ D.real, |B.source.law.prob (fun z =>
    D.schedule.vacant n (D.graph.observed x c) z ∧ D.schedule.vacant n (D.graph.observed y c) z) -
    D.combined B n x c * D.combined B n y c|

theorem positive : 0 < D.degree := lt_of_lt_of_le (by norm_num) D.degree_ge

theorem elapsed (n : ℕ) : 0 ≤ timeSum D.sigma n ∧ timeSum D.sigma n ≤ 1 + D.gamma :=
  ⟨(time_bounds (fun i => (D.inc i).1) n).1,
   (time_bounds (fun i => (D.inc i).1) n).2.trans D.horizon⟩

theorem elapsed_two (n : ℕ) : timeSum D.sigma n ≤ 2 := by
  linarith only [(D.elapsed n).2, D.gamma_eq, D.beta_le]

theorem vertex_bound (hB : D.process.recipe.calibrated B) (hn : n ≤ R) (x : V) :
    D.epsilon / 8 ≤ 1 - timeSum D.sigma n * Fintype.card C / D.degree ∧
    1 - timeSum D.sigma n * Fintype.card C / D.degree ≤ D.vertex B n x := by
  have ht : timeSum D.sigma n * Fintype.card C / D.degree ≤ 1 - D.epsilon / 8 :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (time_bounds (fun i => (D.inc i).1) n).2 (by positivity)) D.positive.le) D.budget
  exact D.graph.vertex_lower D.process hB hn (fun i => (D.inc i).1)
    (fun p => (D.weights p).1) D.positive D.rows ht x

theorem colour_bound (hB : D.process.recipe.calibrated B) (hn : n ≤ R)
    (x : V) (hx : x ∈ D.real) (c : C) :
    max (1 - timeSum D.sigma n) D.gamma / 2 ≤ D.colour B n x c := by
  by_cases hn' : n = 0
  · subst n
    have he : D.schedule.vacant 0 (D.graph.nearby x c) = (fun _ => True) := by
      funext z
      simp [Schedule.vacant, Schedule.selected]
    unfold colour
    rw [he, Law.prob_true]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact max_le (by linarith only [(D.elapsed 0).1]) (by linarith only [D.gamma_eq, D.beta_le])
  refine D.graph.colour_lower D.process hB hn (fun i => (D.inc i).1)
    (fun p => (D.weights p).1) D.positive D.rows D.beta_pos.le D.beta_le D.gamma_eq
    (D.elapsed n).2 D.degree_mean x c (D.size x) ?_
  rcases D.alternatives x hx c with hs | ⟨M, hm⟩
  · exact Or.inl hs
  · exact Or.inr (D.graph.prefix_saving D.real hB (fun _ => Subset.refl _)
      D.first_index D.first_size (Nat.pos_of_ne_zero hn') D.degree_ge D.colours
      D.size D.weights D.rows x c hm)

end VacancyData

end

end TotalColoring.Selection
