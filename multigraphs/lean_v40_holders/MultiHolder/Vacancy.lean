import TotalColoring.SelectionProbabilityVertex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Vacancy and final endpoint mass (Claim 10.2)

The same table of independent records gives all prefixes, the total trial
budget of every path and the final selection estimate at every real vertex.
The menu deletes forbidden pairs by assigning them zero trial weight.
-/

namespace MultiTotal.Holder

open Finset TotalColoring.Selection

noncomputable section

/-- With R rounds the dependency length is 2R. -/
def lambdaThree (R : ℕ) (ε γ : ℝ) : ℝ := lambdaSeven R (lambdaBeta ε γ)

theorem trial_constant (ε γ : ℝ) : lambdaBeta ε γ = 5000 / (γ ^ 2 * ε ^ 2) := by
  rw [lambdaBeta, mul_pow, mul_comm (ε ^ 2)]

theorem lambdaThree_eq (R : ℕ) (ε γ : ℝ) : lambdaThree R ε γ =
    (4 * R + 2 : ℝ) ^ (4 * R + 4) * (10 * (5000 / (γ ^ 2 * ε ^ 2))) ^ (4 * R + 2) := by
  rw [lambdaThree, lambdaSeven, trial_constant]

variable {P V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
    [Fintype C] {R : ℕ} (D : MenuData P V C) (T : D.Parameters R)

local notation "W" => (D.toVacancyData T)

/-- A single law with all the conclusions of Claim 10.2. The bounds also
hold after the final round, and the trial formula holds without clipping. -/
structure Vacancy (B : BitTable P R) : Prop where
  calibrated : (W).process.recipe.calibrated B
  bounds : ∀ n ≤ R, ∀ x ∈ D.real, ∀ c, (W).Bounds B n x c
  trials : ∀ n ≤ R, ∀ p, B.source.openRate ((W).process.tests.schedule R n) p ≤
      ∑ i ∈ earlier R n, B.rate p i ∧
    ∑ i ∈ earlier R n, B.rate p i ≤ lambdaBeta T.epsilon T.gamma * D.weight p / D.degree
  formula : ∀ p i, B.rate p i = trialRate D.degree (T.sigma i) (D.weight p)
    ((W).process.vacancy B ((W).process.left p) i)
    ((W).process.vacancy B ((W).process.right p) i)
  total : ∀ p, ∑ i, B.rate p i ≤ 5000 / (T.gamma ^ 2 * T.epsilon ^ 2) * D.weight p / D.degree
  selected : ∀ x ∈ D.real,
    1 - T.epsilon / 8 - D.tau -
      (9216 * lambdaThree R T.epsilon T.gamma / (T.epsilon * T.gamma) ^ 2 + 1) * D.tau₁ -
        2 * D.degree ^ (-(1 : ℝ) / 5) ≤
      ∑ p ∈ D.graph.incident x, (W).selectedRate B p

/-- The four displayed prefix estimates, with t the elapsed sum of increments. -/
theorem Vacancy.prefix_bounds {D : MenuData P V C} {T : D.Parameters R} {B : BitTable P R}
    (v : Vacancy D T B)
    (n : ℕ) (hn : n ≤ R) (x : V) (hx : x ∈ D.real) (c : C) :
    let t := ∑ i ∈ earlier R n, T.sigma i
    let Λ := lambdaThree R T.epsilon T.gamma
    T.epsilon / 8 ≤ 1 - t * Fintype.card C / D.degree ∧
    1 - t * Fintype.card C / D.degree ≤ (D.toVacancyData T).vertex B n x ∧
    max (1 - t) T.gamma / 2 ≤ (D.toVacancyData T).colour B n x c ∧
    |(D.toVacancyData T).combined B n x c -
        (D.toVacancyData T).colour B n x c * (D.toVacancyData T).vertex B n x| ≤ Λ / D.degree ∧
    (D.toVacancyData T).rowCov B n x c ≤ 3 * Λ * D.degree := by
  have b := v.bounds n hn x hx c
  refine ⟨b.vertex.1, b.vertex.2, b.colour, ?_, b.row⟩
  rw [mul_comm ((D.toVacancyData T).colour B n x c) ((D.toVacancyData T).vertex B n x)]
  exact b.product

/-- The trial estimate also holds for the original weights before deletion. -/
theorem Vacancy.total_full {D : MenuData P V C} {T : D.Parameters R} {B : BitTable P R}
    (v : Vacancy D T B) (p : P) :
    ∑ i, B.rate p i ≤ 5000 / (T.gamma ^ 2 * T.epsilon ^ 2) * D.full p / D.degree := by
  exact (v.total p).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (D.weight_bound p).2 (by positivity))
    (D.toVacancyData T).positive.le)

theorem vacancy_miss
    (few : ∀ x ∈ D.real, ((D.missedAt x).card : ℝ) ≤ D.degree ^ ((4 : ℝ) / 5))
    (x : V) (hx : x ∈ D.real) :
    (∑ i, T.sigma i) * (D.missedAt x).card / D.degree ≤ 2 * D.degree ^ (-(1 : ℝ) / 5) := by
  have hp : 0 < D.degree := (W).positive
  have hsum : ∑ i, T.sigma i ≤ 2 := by
    have h := (W).elapsed_two R
    rw [timeSum, earlier_all] at h
    exact h
  rw [div_le_iff₀ hp, mul_assoc (2 : ℝ), ← Real.rpow_add_one hp.ne',
    show -(1 : ℝ) / 5 + 1 = (4 : ℝ) / 5 by norm_num]
  exact mul_le_mul hsum (few x hx) (Nat.cast_nonneg _) (by norm_num)

theorem claim_10_2
    (steps : (W).SmallSteps)
    (simple : ∀ p, D.full p ≠ 0 → D.a p ≠ D.b p)
    (htau : 0 ≤ D.tau)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / D.degree = 1 - T.epsilon / 8)
    (miss : ∀ x ∈ D.real, (∑ i, T.sigma i) * (D.missedAt x).card / D.degree ≤
      2 * D.degree ^ (-(1 : ℝ) / 5)) :
    ∃ B, Vacancy D T B := by
  obtain ⟨B, hB, bounds, _, formula⟩ := (W).exists_process
  refine ⟨B, hB, bounds, fun _ hn => (W).trial_bounds hB hn, formula, ?_, ?_⟩
  · intro p
    have h := ((W).trial_bounds hB (le_refl R) p).2
    rw [earlier_all] at h
    rw [← trial_constant]
    exact h
  · exact fun x hx => D.selected_vertex T hB steps simple htau endtime x hx (miss x hx)

theorem claim_10_2_of_misses
    (steps : (W).SmallSteps)
    (simple : ∀ p, D.full p ≠ 0 → D.a p ≠ D.b p)
    (htau : 0 ≤ D.tau)
    (endtime : (∑ i, T.sigma i) * Fintype.card C / D.degree = 1 - T.epsilon / 8)
    (few : ∀ x ∈ D.real, ((D.missedAt x).card : ℝ) ≤ D.degree ^ ((4 : ℝ) / 5)) :
    ∃ B, Vacancy D T B :=
  claim_10_2 D T steps simple htau endtime (vacancy_miss D T few)

end

end MultiTotal.Holder
