import TotalColoring.EvenMoments

/-! Section 3. For a test depending only on U, a resampling outside U
costs zero. Inside U the squared change is at most b². The even-moment
bound therefore has a constant depending only on the moment order. -/

namespace TotalColoring.Round

open Finset Selection

private theorem resampling {P : Type} [Fintype P] [DecidableEq P]
    (D : Source P Bool) (U : Finset P) (f : (P → Bool) → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (depends : ∀ x y : P → Bool, (∀ i ∈ U, x i = y i) → f x = f y)
    (step : ∀ i ∈ U, ∀ x y : P → Bool, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ b)
    (x : P → Bool) : D.psi f x ≤ U.card * b ^ 2 := by
  calc
    _ ≤ ∑ i, if i ∈ U then b ^ 2 else 0 := by
      apply sum_le_sum
      intro i _
      have same (y : P → Bool) (j : P) (ne : j ≠ i) :
          x j = (Source.flipOn {i} (x, y)).1 j := by simp [Source.flipOn, ne]
      refine le_trans ?_ (D.law.avg_const _).le
      apply D.law.avg_le
      intro y
      by_cases hi : i ∈ U
      · rw [ite_eq_left hi]
        apply sq_le_sq.mpr
        rw [abs_of_nonneg hb]
        exact step i hi x _ (same y)
      · have eq := depends x _ fun j hj => same y j (fun h => hi (h ▸ hj))
        simp [Source.change, eq, hi]
    _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

private theorem tail {Ω : Type} (μ : Law Ω) (f : Ω → ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    μ.prob (fun x => t < |f x - μ.avg f|) * t ^ (2 * k) ≤
      μ.avg (fun x => |f x - μ.avg f| ^ (2 * k)) := by
  unfold Law.prob Law.avg
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h.le _) (μ.nonneg x hx)
  · rw [zero_mul]
    exact mul_nonneg (μ.nonneg x hx) (pow_nonneg (abs_nonneg _) _)

theorem concentration (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Type} [Fintype P] [DecidableEq P] (D : Source P Bool)
      (U : Finset P) (f : (P → Bool) → ℝ) (b t : ℝ), 0 ≤ b → 0 < t →
      (∀ x y : P → Bool, (∀ i ∈ U, x i = y i) → f x = f y) →
      (∀ i ∈ U, ∀ x y : P → Bool, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ b) →
      D.law.prob (fun x => t < |f x - D.law.avg f|) * t ^ (2 * k) ≤
        C * (U.card * b ^ 2) ^ k := by
  refine ⟨Source.budget (fun _ => 1) k, ?_, ?_⟩
  · induction k with
    | zero => rw [Source.budget]; exact zero_le_one
    | succ k ih => rw [Source.budget]; positivity
  intro P _ _ D U f b t hb ht depends step
  refine (tail D.law f ht k).trans ?_
  have eq : D.law.avg (fun x => |f x - D.law.avg f| ^ (2 * k)) = D.moment f k := by
    unfold Source.moment Source.power Source.centered
    simp only [(even_two_mul k).pow_abs]
  rw [eq]
  apply D.moments
  intro i _ _
  rw [one_mul]
  refine le_trans ?_ (D.law.avg_const _).le
  exact D.law.avg_le fun x =>
    pow_le_pow_left₀ (D.psi_nonneg f x) (resampling D U f b hb depends step x) i

end TotalColoring.Round
