import TotalColoring.ScoreMoments
import TotalColoring.SelectionLocalOutcome

/-! A uniform degree threshold for the waiting counts. If the dependency
degree grows at most as the a-th power of the graph degree, moment order
2(a + 1) leaves one factor of the graph degree to absorb all constants. -/

namespace TotalColoring.Selection.VacancyData

noncomputable section

def priceCoefficient (R k : ℕ) (Λ : ℝ) : ℝ :=
  let m := k * (4 * R + 3)
  Source.budget (fun _ => 1) k *
    (2 * ((4 * Λ + m) * (12 * Λ + m) ^ (4 * R + 2))) ^ k

def momentThreshold (R a : ℕ) (ε Λ c : ℝ) : ℕ :=
  ⌈priceCoefficient R (a + 1) Λ * (4 * (c + 1)) / (2 * ε / 3) ^ (2 * (a + 1))⌉₊

private theorem coeff_nn (R k : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    0 ≤ priceCoefficient R k Λ := by
  have nn (j : ℕ) : 0 ≤ Source.budget (fun _ => 1) j := by
    induction j with
    | zero => rw [Source.budget]; exact zero_le_one
    | succ j ih =>
      rw [Source.budget]
      positivity
  have := nn k
  unfold priceCoefficient
  dsimp only
  positivity

private theorem polynomial_bound {a dep : ℕ} {d c A t : ℝ}
    (hd : 1 ≤ d) (hA : 0 ≤ A) (ht : 0 < t)
    (large : A * (4 * (c + 1)) / t ≤ d) (degree : (dep : ℝ) ≤ c * d ^ a) :
    A / d ^ (a + 1) ≤ localRisk dep * t := by
  have pos := zero_lt_one.trans_le hd
  have bound : 4 * ((dep : ℝ) + 1) ≤ 4 * (c + 1) * d ^ a := by
    linarith only [degree, show 1 ≤ d ^ a from one_le_pow₀ hd]
  rw [localRisk, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity),
    pow_succ]
  calc
    _ ≤ A * (4 * (c + 1) * d ^ a) := mul_le_mul_of_nonneg_left bound hA
    _ = A * (4 * (c + 1)) * d ^ a := (mul_assoc _ _ _).symm
    _ ≤ d * t * d ^ a := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp large) (by positivity)
    _ = _ := by ring

section

variable {P V C : Type} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
    [Fintype C] {R : ℕ} (W : VacancyData P V C R)

theorem momentPrice_eq (k : ℕ) :
    W.momentPrice (12 * W.budgetConstant) k =
      priceCoefficient R k W.budgetConstant / W.degree ^ k := by
  unfold momentPrice priceCoefficient
  dsimp only
  rw [div_mul_eq_mul_div, div_pow, ← mul_div_assoc]

theorem momentPrice_le_risk {a dep : ℕ} {c : ℝ}
    (large : (momentThreshold R a W.epsilon W.budgetConstant c : ℝ) ≤ W.degree)
    (degree : (dep : ℝ) ≤ c * W.degree ^ a) :
    W.momentPrice (12 * W.budgetConstant) (a + 1) ≤
      localRisk dep * (2 * W.epsilon / 3) ^ (2 * (a + 1)) := by
  have pos := W.epsilon_pos
  rw [W.momentPrice_eq]
  exact polynomial_bound (by linarith only [W.degree_ge]) (coeff_nn _ _ W.budget_nn)
    (by positivity) ((Nat.le_ceil _).trans large) degree

end

/-- The threshold is chosen before the host, the finite index types,
the vacancy data and the actual dependency degree. -/
theorem exists_moment_threshold (R a : ℕ) (ε Λ c : ℝ) :
    ∃ D : ℕ, ∀ {P V C : Type} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
      [Fintype C] (W : VacancyData P V C R) (dep : ℕ),
      (D : ℝ) ≤ W.degree → W.epsilon = ε → W.budgetConstant = Λ →
      (dep : ℝ) ≤ c * W.degree ^ a →
      W.momentPrice (12 * W.budgetConstant) (a + 1) ≤
        localRisk dep * (2 * W.epsilon / 3) ^ (2 * (a + 1)) := by
  refine ⟨momentThreshold R a ε Λ c, ?_⟩
  intro P V C _ _ _ _ _ W dep large he hΛ degree
  exact W.momentPrice_le_risk (by rwa [he, hΛ]) degree

end
end TotalColoring.Selection.VacancyData
