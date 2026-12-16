import MultiWalk.Level
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! Lemma 9.2 with the normalized parameters of the paper. We use only
the cut inequality from Lemma 9.1 for the designated set W. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk

variable {t₀ Δ N₀ γ₀ β₀ : ℝ}

theorem level_cut_constant (ht : 0 < t₀) (hn : 0 < N₀) (hb : 0 < β₀) (Δ : ℝ) :
    2 * Real.sqrt (2 * N₀ * ((t₀ * β₀) ^ 2 / (16 * N₀))) * Δ / t₀ =
      β₀ * Δ / Real.sqrt 2 := by
  have rad : 2 * N₀ * ((t₀ * β₀) ^ 2 / (16 * N₀)) =
      (t₀ * β₀ / (2 * Real.sqrt 2)) ^ 2 := by
    rw [div_pow, mul_pow 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    ring
  rw [rad, Real.sqrt_sq (by positivity)]
  field_simp

theorem paper_level {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (h : Kernel A) (W : Finset V) (ht : 0 < t₀) (hd : 0 < Δ) (hb : 0 < β₀)
    (enough : 4 / t₀ ≤ N₀)
    (cuts : ∀ U : Finset V, (U.card : ℝ) ≤ N₀ * Δ →
      γ₀ * Δ ≤ ((U ∩ W).card : ℝ) → β₀ * Δ ≤ cut A U)
    {f : V → ℝ} (pos : ∀ i, 0 ≤ f i) (mass : ∑ i, f i ≤ 1)
    (small : normSq f - normSq (A *ᵥ f) ≤ (t₀ * β₀) ^ 2 / (16 * N₀) / Δ) :
    ∃ t, t₀ / (2 * Δ) ≤ t ∧ t ≤ t₀ / Δ ∧
      above (A *ᵥ f) (t₀ / Δ) ⊆ above (f + A *ᵥ f) t ∧
      ((above (f + A *ᵥ f) t).card : ℝ) ≤ N₀ * Δ ∧
      cut A (above (f + A *ᵥ f) t) ≤ β₀ * Δ / Real.sqrt 2 ∧
      (((above (f + A *ᵥ f) t) ∩ W).card : ℝ) < γ₀ * Δ := by
  have hn : 0 < N₀ := lt_of_lt_of_le (by positivity) enough
  have room : 4 ≤ t₀ / Δ * (N₀ * Δ) := by
    rw [show t₀ / Δ * (N₀ * Δ) = N₀ * t₀ by field_simp]
    exact (div_le_iff₀ ht).mp enough
  have bound : N₀ * Δ * (2 * (normSq f - normSq (A *ᵥ f))) ≤
      (t₀ / Δ / 2 * (β₀ * Δ / Real.sqrt 2)) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small
      (by norm_num : (0 : ℝ) ≤ 2)) (mul_pos hn hd).le).trans_eq ?_
    rw [mul_pow (t₀ / Δ / 2), div_pow (β₀ * Δ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    ring
  obtain ⟨t, low, high, size, few, outside⟩ :=
    level h (div_pos ht hd) (mul_pos hn hd) (by positivity) room pos mass bound
  refine ⟨t, ?_, high.le, ?_, size, few, ?_⟩
  · rw [show t₀ / (2 * Δ) = t₀ / Δ / 2 by field_simp]
    exact low
  · intro y hy
    exact by_contra fun miss => (not_lt.mpr (outside y miss)) (mem_above.mp hy)
  · by_contra! big
    exact (not_lt.mpr (cuts _ size big)) (few.trans_lt
      (div_lt_self (mul_pos hb hd) Real.one_lt_sqrt_two))

end MultiTotal.Walk
