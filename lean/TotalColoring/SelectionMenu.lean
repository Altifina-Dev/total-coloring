import TotalColoring.SelectionMenuGeometry

/-!
# Vacancy estimates from nonadjacency counts and path rows

At a vertex of high degree remove the missed vertices and orient the
remaining nonadjacent pairs. Opposite-end exclusions leave at least
half the weight of each required row. This supplies the menu field of
the vacancy induction from graph and matrix inequalities.
-/

namespace TotalColoring.Selection.MenuData

open Finset

noncomputable section

variable {P V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  (D : MenuData P V C)

private theorem union_card (A B : Finset V) :
    ((A ∪ B).card : ℝ) ≤ A.card + (B.card : ℝ) := by
  exact_mod_cast card_union_le A B

theorem three_size (x y z : V) : ((D.three x y z).card : ℝ) ≤ 3 * (D.degree + 1) := by
  unfold three
  linarith only [union_card (D.graph.closed x) (D.graph.closed y),
    union_card (D.graph.closed x ∪ D.graph.closed y) (D.graph.closed z),
    D.size x, D.size y, D.size z]

theorem four_size (x y z : V) (p : P) :
    ((D.four x y z p).card : ℝ) ≤ 4 * (D.degree + 1) := by
  unfold four
  linarith only [union_card (D.three x y z) (D.graph.closed (D.other y p)),
    D.three_size x y z, D.size (D.other y p)]

theorem three_sub (x y z : V) : D.three x y z ⊆ D.real :=
  union_subset (union_subset (D.closed_sub x) (D.closed_sub y)) (D.closed_sub z)

theorem saving (x : V) (c : C) (H : Finset (V × V)) (hs : H ⊆ D.labels x c)
    (many : D.beta * D.degree ^ 2 / 20 ≤ H.card) (orient : ∀ i ∈ H, i.swap ∉ H) :
    SavingMenu (D.menu x c H) (D.graph.tests D.real D.closedOn) (D.graph.nearby x c)
      D.weight D.beta D.degree := by
  refine ⟨many, ?_, ?_, D.compatible hs, D.injective hs orient⟩
  · intro i hi
    obtain ⟨hy, _, _, hm, _⟩ := D.label_ends (hs hi)
    refine D.avoid_mass (D.closed_sub x hy) hm (D.three_sub x i.1 i.2)
      (fun _ h => mem_union_left _ (mem_union_right _ h)) ?_
    linarith only [D.degree_ge, D.three_size x i.1 i.2]
  · intro i hi p _
    obtain ⟨_, hz, _, _, hm⟩ := D.label_ends (hs hi)
    exact D.avoid_mass (D.closed_sub x hz) hm
      (union_subset (D.three_sub x i.1 i.2) (D.closed_sub (D.other i.1 p)))
      (fun _ h => mem_union_left _ (mem_union_right _ h)) (D.four_size x i.1 i.2 p)

theorem alternatives (x : V) (hx : x ∈ D.real) (c : C) :
    ((D.graph.closed x).card : ℝ) ≤ (1 - D.beta / 100) * D.degree + 1 ∨
    ∃ M : Menu (V × V) P, SavingMenu M (D.graph.tests D.real D.closedOn)
      (D.graph.nearby x c) D.weight D.beta D.degree := by
  by_cases h : ((D.graph.closed x).card : ℝ) ≤ (1 - D.beta / 100) * D.degree + 1
  · exact Or.inl h
  let N := (D.graph.closed x).erase x
  have hc : (N.card : ℝ) + 1 = (D.graph.closed x).card := by
    exact_mod_cast card_erase_add_one (D.refl x hx)
  have he : N ⊆ D.real := fun _ hy => D.closed_sub x (mem_erase.mp hy).2
  obtain ⟨hmany, hmiss⟩ := D.dense x hx (by
    change (1 - D.beta / 100) * D.degree ≤ (N.card : ℝ)
    linarith only [hc, h])
  have hs : (N.card : ℝ) ≤ D.degree := by linarith only [hc, D.size x]
  obtain ⟨H, sub, many, orient⟩ := many_nonedges D.graph.closed N (D.missed c)
    (fun y hy => D.refl y (he hy)) (fun _ _ _ _ h' => D.closed_symm h')
    hs (hmiss c) D.pair_loss hmany
  exact Or.inr ⟨D.menu x c H, D.saving x c H sub many orient⟩

variable [Fintype C] {R : ℕ}

/-- The remaining hypotheses concern only the numerical parameters and
round schedule of the vacancy argument. -/
structure Parameters (D : MenuData P V C) (R : ℕ) where
  epsilon : ℝ
  gamma : ℝ
  sigma : Fin R → ℝ
  first : Fin R
  first_index : first.val = 0
  first_size : sigma first = 1 / 1000
  beta_pos : 0 < D.beta
  beta_le : D.beta ≤ 1
  epsilon_pos : 0 < epsilon
  gamma_pos : 0 < gamma
  gamma_eq : gamma = D.beta / 10000000000000
  small : epsilon * gamma ≤ 1
  degree_trial : lambdaBeta epsilon gamma ≤ D.degree
  degree_mean : 1 / D.degree ≤ D.beta / 1000000000
  degree_cov : lambdaSeven R (lambdaBeta epsilon gamma) / D.degree ≤ epsilon * gamma / 32
  colours : (Fintype.card C : ℝ) ≤ D.degree
  inc : ∀ i, 0 ≤ sigma i ∧ sigma i ≤ 1
  horizon : ∑ i, sigma i ≤ 1 + gamma
  budget : (∑ i, sigma i) * Fintype.card C / D.degree ≤ 1 - epsilon / 8

/-- This instance can be used directly in `VacancyData.exists_process`. -/
def toVacancyData (T : D.Parameters R) : VacancyData P V C R where
  graph := D.graph
  real := D.real
  closedOn := D.closedOn
  refl := D.refl
  a := D.a
  b := D.b
  ends := D.ends
  degree := D.degree
  beta := D.beta
  epsilon := T.epsilon
  gamma := T.gamma
  sigma := T.sigma
  weight := D.weight
  first := T.first
  first_index := T.first_index
  first_size := T.first_size
  beta_pos := T.beta_pos
  beta_le := T.beta_le
  epsilon_pos := T.epsilon_pos
  gamma_pos := T.gamma_pos
  gamma_eq := T.gamma_eq
  small := T.small
  degree_ge := D.degree_ge
  degree_trial := T.degree_trial
  degree_mean := T.degree_mean
  degree_cov := T.degree_cov
  colours := T.colours
  size := D.size
  inc := T.inc
  horizon := T.horizon
  budget := T.budget
  weights := D.weights
  rows := D.rows
  alternatives := D.alternatives

theorem excluded_rate (T : D.Parameters R) {B : BitTable P R}
    (hB : (D.toVacancyData T).process.recipe.calibrated B) (p : P)
    (h : D.b p ∈ D.graph.closed (D.a p)) (i : Fin R) : B.rate p i = 0 := by
  rw [(D.toVacancyData T).trial_formula hB]
  have hw : (D.toVacancyData T).weight p = 0 := ite_eq_left h
  simp only [trialRate, hw, mul_zero, zero_div]

end

end TotalColoring.Selection.MenuData
