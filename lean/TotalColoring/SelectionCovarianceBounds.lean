import TotalColoring.SelectionCovarianceRow

/-!
# The two covariance bounds in the notation of Section 8

Use the common constant with influence length twice the allowed number
of rounds. The derivation below uses the finite law on full per-path
records, the incidence assumptions, and an upper bound on the opening
probabilities. The opening bound itself is an input to the induction.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

/-- The constant λ₇ for a cap R on the number of rounds and Λ = λβ. -/
def lambdaSeven (R : ℕ) (Λ : ℝ) : ℝ :=
  (4 * R + 2 : ℝ) ^ (4 * R + 4) * (10 * Λ) ^ (4 * R + 2)

theorem covariance_constants {n R : ℕ} (hn : n ≤ R) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    let k := (4 * n + 2 + 10 * Λ) ^ (4 * n)
    2 * Λ + 8 * Λ ^ 2 * k ≤ lambdaSeven R Λ ∧
      15 * Λ * k ≤ 3 * lambdaSeven R Λ := by
  let u := (4 * R + 2 : ℝ)
  let v := 10 * Λ
  let z := (4 * n + 2 + 10 * Λ : ℝ)
  have hΛ₀ : 0 ≤ Λ := by linarith
  have hu : 2 ≤ u := by unfold u; linarith [Nat.cast_nonneg (α := ℝ) R]
  have hv : 10 ≤ v := by unfold v; linarith
  have hz : 1 ≤ z := by unfold z; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz' : z ≤ u + v := by
    unfold z u v
    linarith only [show (n : ℝ) ≤ R from Nat.cast_le.mpr hn]
  have huz : z ≤ u * v := by
    linarith only [hz', hu, hv, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  have hk : z ^ (4 * n) ≤ (u * v) ^ (4 * R) :=
    (pow_le_pow_left₀ (zero_le_one.trans hz) huz _).trans
      (pow_le_pow_right₀ (hz.trans huz) (by omega))
  have hk' : 1 ≤ z ^ (4 * n) := one_le_pow₀ hz
  have hfactor : 10 * Λ ^ 2 * z ^ (4 * n) ≤ lambdaSeven R Λ := by
    have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ (by linarith)
    have hbase : 10 * Λ ^ 2 ≤ u ^ 4 * v ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right hu4 (sq_nonneg v)
      unfold v at hh ⊢
      linarith only [hh, sq_nonneg Λ]
    calc
      _ ≤ u ^ 4 * v ^ 2 * (u * v) ^ (4 * R) :=
        mul_le_mul hbase hk (zero_le_one.trans hk') (mul_nonneg (zero_le_one.trans hu4) (sq_nonneg v))
      _ = _ := by
        change _ = u ^ (4 * R + 4) * v ^ (4 * R + 2)
        rw [mul_pow u v, pow_add, pow_add]
        ring
  have hmono : Λ ≤ Λ ^ 2 := by linarith only [mul_le_mul_of_nonneg_left hΛ hΛ₀]
  change 2 * Λ + 8 * Λ ^ 2 * z ^ (4 * n) ≤ _ ∧ 15 * Λ * z ^ (4 * n) ≤ _
  constructor
  · linarith only [hfactor, hmono, mul_le_mul_of_nonneg_left hk' (sq_nonneg Λ)]
  · linarith only [hfactor, mul_le_mul_of_nonneg_right hmono (zero_le_one.trans hk'),
      mul_nonneg hΛ₀ (zero_le_one.trans hk')]

namespace Incidence

variable {P A V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  [Fintype C] [Fintype A]

omit [Fintype P] [Fintype A] in
/-- Joint vacancy is equivalently the absence of selections on the union. -/
theorem vacant_union (S : Schedule P A) (n : ℕ) (U V : Finset P) (x : P → A) :
    S.vacant n (U ∪ V) x ↔ S.vacant n U x ∧ S.vacant n V x := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (mem_union_left _ hp), fun p hp => h p (mem_union_right _ hp)⟩
  · intro h p hp
    exact (mem_union.mp hp).elim (h.1 p) (h.2 p)

/-- The simultaneous bounds for a vertex and a colour over an arbitrary
finite test family Y. The vertices in Y use symmetric closed neighbourhoods. -/
theorem covariance_bounds (I : Incidence P V C) (D : Source P A) (S : Schedule P A)
    (hs : I.respects S) (rate : P → ℝ) (hrate : ∀ p, D.openRate S p ≤ rate p) {Λ Δ : ℝ}
    (hΛ : 1 ≤ Λ) (hΔ : 2 ≤ Δ) (hr : (Fintype.card C : ℝ) ≤ Δ)
    (hclosed : ∀ x, ((I.closed x).card : ℝ) ≤ Δ + 1)
    (hrow : ∀ x c, ∑ p ∈ I.row x c, rate p ≤ Λ / Δ)
    (Y : Finset V) (hrefl : ∀ y ∈ Y, y ∈ I.closed y)
    (hsymm : ∀ y ∈ Y, ∀ z ∈ I.closed y, y ∈ I.closed z)
    {n R : ℕ} (hn : n ≤ R) (x : V) (c : C) :
    let W := fun y => S.vacant n (I.observed y c)
    |D.law.prob (W x) -
      D.law.prob (S.vacant n (I.incident x)) * D.law.prob (S.vacant n (I.nearby x c))| ≤
        lambdaSeven R Λ / Δ ∧
    ∑ y ∈ Y, |D.law.prob (fun z => W x z ∧ W y z) - D.law.prob (W x) * D.law.prob (W y)| ≤
        3 * lambdaSeven R Λ * Δ := by
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΔ₀ : 0 ≤ Δ := by linarith
  have bounds := covariance_constants hn hΛ
  constructor
  · have he : S.vacant n (I.observed x c) =
        (fun z => S.vacant n (I.incident x) z ∧ S.vacant n (I.nearby x c) z) := by
      funext z
      exact propext (vacant_union _ _ _ _ _)
    dsimp only
    rw [he]
    exact (I.vacancy_product_error D S hs rate hrate hΛ₀ hΔ hr hclosed hrow n x c).trans
      (div_le_div_of_nonneg_right bounds.1 hΔ₀)
  · refine (I.vacancy_row D S hs rate hrate hΛ₀ hΔ hr hclosed hrow Y hrefl hsymm n x c).trans ?_
    linarith only [mul_le_mul_of_nonneg_right bounds.2 hΔ₀]

end Incidence

end

end TotalColoring.Selection
