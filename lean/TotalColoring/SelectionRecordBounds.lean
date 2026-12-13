import TotalColoring.SelectionRecordGraph

/-!
# Opening and covariance estimates for prefixes of the record law

The induction hypotheses enter only at indices strictly before n.
The sum of trial rates is bounded by the manuscript constant using the
pointwise lower bound on both endpoint vacancies. The path row bound
then supplies both covariance estimates on the full finite run space.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P V C : Type*} {R n : ℕ}

def lambdaBeta (ε γ : ℝ) : ℝ := 5000 / (ε * γ) ^ 2

def trialRate (Δ σ f g₁ g₂ : ℝ) : ℝ := 2 * σ * f / (Δ * g₁ * g₂)

theorem rate_bound {ε γ Δ σ f g₁ g₂ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hΔ : 0 < Δ) (hσ : 0 ≤ σ) (hf : 0 ≤ f)
    (h₁ : ε * γ / 32 ≤ g₁) (h₂ : ε * γ / 32 ≤ g₂) :
    trialRate Δ σ f g₁ g₂ ≤ (2048 / (ε * γ) ^ 2 * f / Δ) * σ := by
  have hx : 0 < ε * γ / 32 := by positivity
  have hd : Δ * (ε * γ / 32) * (ε * γ / 32) ≤ Δ * g₁ * g₂ :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₁ hΔ.le) h₂ hx.le
      (mul_nonneg hΔ.le (hx.le.trans h₁))
  calc
    _ ≤ 2 * σ * f / (Δ * (ε * γ / 32) * (ε * γ / 32)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hd
    _ = _ := by field_simp; ring

/-- An explicit degree condition suffices to make the prescribed trial
probability valid. -/
theorem trialRate_unit {ε γ Δ σ f g₁ g₂ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hΔ : lambdaBeta ε γ ≤ Δ)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (h₁ : ε * γ / 32 ≤ g₁) (h₂ : ε * γ / 32 ≤ g₂) :
    0 ≤ trialRate Δ σ f g₁ g₂ ∧ trialRate Δ σ f g₁ g₂ ≤ 1 := by
  have hx : 0 < ε * γ / 32 := by positivity
  have ha := hx.trans_le h₁
  have hb := hx.trans_le h₂
  have hD : 0 < Δ := lt_of_lt_of_le (by unfold lambdaBeta; positivity) hΔ
  constructor
  · unfold trialRate; positivity
  · refine (rate_bound hε hγ hD hσ hf h₁ h₂).trans ?_
    have h₀ : 0 ≤ 2048 / (ε * γ) ^ 2 * f / Δ := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left hσ' h₀) ?_
    rw [mul_one, div_le_iff₀ hD, one_mul]
    refine le_trans (mul_le_mul_of_nonneg_left hf' (by positivity)) ?_
    rw [mul_one]
    exact (div_le_div_of_nonneg_right (by norm_num : (2048 : ℝ) ≤ 5000)
      (sq_nonneg _)).trans hΔ

namespace BitTable

variable (B : BitTable P R)

/-- Vacancy values may vary with both the path and the round. They can
be chosen from the laws of earlier selections. -/
structure Prefix (n : ℕ) (Δ ε γ : ℝ) (σ : Fin R → ℝ) (f : P → ℝ) where
  left : P → Fin R → ℝ
  right : P → Fin R → ℝ
  inc : ∀ i ∈ earlier R n, 0 ≤ σ i
  total : ∑ i ∈ earlier R n, σ i ≤ 2
  nonneg : ∀ p, 0 ≤ f p
  lower_left : ∀ p i, i ∈ earlier R n → ε * γ / 32 ≤ left p i
  lower_right : ∀ p i, i ∈ earlier R n → ε * γ / 32 ≤ right p i
  rates : ∀ p i, i ∈ earlier R n → B.rate p i = trialRate Δ (σ i) (f p) (left p i) (right p i)

variable {Δ ε γ : ℝ} {σ : Fin R → ℝ} {f : P → ℝ}

theorem prefix_budget (data : B.Prefix n Δ ε γ σ f)
    (hε : 0 < ε) (hγ : 0 < γ) (hΔ : 0 < Δ) (p : P) :
    ∑ i ∈ earlier R n, B.rate p i ≤ lambdaBeta ε γ * f p / Δ := by
  have hf := data.nonneg p
  let k := 2048 / (ε * γ) ^ 2 * f p / Δ
  have hk : 0 ≤ k := by unfold k; positivity
  calc
    _ ≤ ∑ i ∈ earlier R n, k * σ i := by
      apply sum_le_sum
      intro i hi
      rw [data.rates p i hi]
      exact rate_bound hε hγ hΔ (data.inc i hi) hf
        (data.lower_left p i hi) (data.lower_right p i hi)
    _ ≤ k * 2 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left data.total hk
    _ = 4096 / (ε * γ) ^ 2 * f p / Δ := by unfold k; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num : (4096 : ℝ) ≤ 5000) (sq_nonneg _)) hf) hΔ.le

theorem prefix_open [DecidableEq P] (T : Tests P) (data : B.Prefix n Δ ε γ σ f)
    (hε : 0 < ε) (hγ : 0 < γ) (hΔ : 0 < Δ) (p : P) :
    B.source.openRate (T.schedule R n) p ≤ lambdaBeta ε γ * f p / Δ :=
  (T.prefix_rate B n p).trans (B.prefix_budget data hε hγ hΔ p)

end BitTable

namespace Incidence

variable [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C] [Fintype C]
  (I : Incidence P V C) (Y : Finset V) (hc : I.closedOn Y)

/-- Both covariance estimates on the full record space at time n. The
input from the probability induction concerns only the first n rows
of trial rates. Future trials and all thinning rates are unrestricted
apart from belonging to the unit interval. -/
theorem prefix_covariance (B : BitTable P R) {Δ ε γ : ℝ} {σ : Fin R → ℝ} {f : P → ℝ}
    (hn : n ≤ R) (data : B.Prefix n Δ ε γ σ f)
    (hε : 0 < ε) (hγ : 0 < γ) (hsmall : ε * γ ≤ 1) (hΔ : 2 ≤ Δ)
    (hr : (Fintype.card C : ℝ) ≤ Δ) (hclosed : ∀ x, ((I.closed x).card : ℝ) ≤ Δ + 1)
    (hrow : ∀ x c, ∑ p ∈ I.row x c, f p ≤ 1)
    (hrefl : ∀ y ∈ Y, y ∈ I.closed y) (x : V) (c : C) :
    let S := (I.tests Y hc).schedule R R
    let W := fun y => S.vacant n (I.observed y c)
    let μ := B.source.law
    let L := lambdaSeven R (lambdaBeta ε γ)
    |μ.prob (W x) - μ.prob (S.vacant n (I.incident x)) * μ.prob (S.vacant n (I.nearby x c))| ≤
      L / Δ ∧
    ∑ y ∈ Y, |μ.prob (fun z => W x z ∧ W y z) - μ.prob (W x) * μ.prob (W y)| ≤
      3 * L * Δ := by
  have hD : 0 < Δ := by linarith
  have hl : 1 ≤ lambdaBeta ε γ := by
    unfold lambdaBeta
    rw [le_div_iff₀ (by positivity), one_mul]
    have hpos := mul_pos hε hγ
    linarith only [mul_le_mul hsmall hsmall hpos.le zero_le_one]
  let w (p : P) := lambdaBeta ε γ * f p / Δ
  have hrows (v : V) (a : C) : ∑ p ∈ I.row v a, w p ≤ lambdaBeta ε γ / Δ := by
    unfold w
    simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left (hrow v a) (zero_le_one.trans hl))
      (by positivity)
  have h := I.covariance_bounds B.source ((I.tests Y hc).schedule R n)
    (I.respects_tests Y hc R n) w (B.prefix_open _ data hε hγ hD) hl hΔ hr hclosed hrows Y
    hrefl (fun v hv z hz => (hc v hv z hz).2) hn x c
  dsimp only at h
  simp_rw [(I.tests Y hc).prefix_vacant hn] at h
  exact h

end Incidence

end

end TotalColoring.Selection
