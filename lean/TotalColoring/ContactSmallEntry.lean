import TotalColoring.ContactNumbers

/-! A single upper bound for the real endpoint entries.
Each round imposes two affine inequalities in the entry bound.
Their coefficients depend only on the numerical parameters. -/

namespace TotalColoring.Selection.VacancyData

open Finset

private theorem finite_slopes {I : Type} [Fintype I] (f : I → ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Icc (0 : ℝ) r, ∀ i, f i * t ≤ a := by
  let B := ∑ i, |f i|
  have nn : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have pos : 0 < B + 1 := by positivity
  refine ⟨a / (B + 1), div_pos ha pos, ?_⟩
  intro t ht i
  have bound : f i ≤ B :=
    (le_abs_self _).trans (single_le_sum (f := fun j => |f j|)
      (fun _ _ => abs_nonneg _) (mem_univ i))
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (bound.trans (le_add_of_nonneg_right zero_le_one))
    ht.1).trans ((le_div_iff₀ pos).mp ht.2)

/-- The entry cutoff is chosen before the path system and schedule.
Zero entries are allowed throughout the resulting closed interval. -/
theorem exists_small_entry (R : ℕ) {ε γ A L δ E : ℝ}
    (size : A ≤ 1) (limit : 0 ≤ L) (gap : 0 < δ) (pos : 0 < E)
    (small : R * E ≤ ε / (200 * lambdaBeta ε γ)) (slack : A + δ < L) :
    ∃ bound : ℝ, 0 < bound ∧
      ∀ {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
        [DecidableEq C] (W : VacancyData P Z C R), W.epsilon = ε → W.gamma = γ →
        ∀ τ₁ ∈ Set.Icc (0 : ℝ) bound, W.CostNumbers τ₁ A L δ E := by
  let Λ := lambdaBeta ε γ
  let S := 4 * (256 / (ε ^ 2 * γ))
  let roots := 8 * Λ * (256 / (ε ^ 2 * γ)) * A
  let impact (n : ℕ) := (2 + (n + 1 : ℝ)) * (12 * Λ + 2 + (n + 1 : ℝ)) ^ n
  let mean (i : Fin R) :=
    768 * lambdaSeven R Λ * A / (ε ^ 2 * γ) + S * impact (2 * i.val)
  let price (i : Fin R) :=
    let m := 2 * (4 * i.val + 3)
    Source.budget (fun _ => 1) 2 *
      (S * ((roots + 2 + m) * (12 * Λ + 2 + m) ^ (4 * i.val + 2))) ^ 2
  obtain ⟨u, hu, unit⟩ := finite_slopes (fun _ : Unit => S) zero_lt_one
  obtain ⟨v, hv, avg⟩ := finite_slopes mean (sub_pos.mpr slack)
  obtain ⟨w, hw, fourth⟩ := finite_slopes price (show 0 < E * δ ^ (2 * 2) by positivity)
  refine ⟨min u (min v w), lt_min hu (lt_min hv hw), ?_⟩
  intro P Z C _ _ _ _ _ W he hg τ₁ hτ
  obtain ⟨ht, ht'⟩ := Set.mem_Icc.mp hτ
  obtain ⟨htu, htvw⟩ := le_min_iff.mp ht'
  obtain ⟨htv, htw⟩ := le_min_iff.mp htvw
  have hΛ : W.budgetConstant = Λ := by rw [budgetConstant, he, hg]
  have hS : W.contactScale = S := by rw [contactScale, he, hg]
  refine ⟨ht, size, limit, gap, ?_, ?_, ?_, ?_⟩
  · rw [hS]
    exact unit τ₁ ⟨ht, htu⟩ ()
  · intro i
    have hi : W.impactBound (2 * i.val) = impact (2 * i.val) := by rw [impactBound, hΛ]
    have h := avg τ₁ ⟨ht, htv⟩ i
    rw [contactMean, covarianceConstant, hΛ, he, hg, hS, hi]
    unfold mean at h
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  · intro i
    rw [historyPrice, hS, contactRoots, hΛ, he, hg]
    exact fourth τ₁ ⟨ht, htw⟩ i
  · rw [he, hΛ]
    exact small

end TotalColoring.Selection.VacancyData
