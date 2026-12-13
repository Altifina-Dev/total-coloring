import TotalColoring.ReturnLossPower

/-! Telescope squared norms at odd exponents. The second step in a
pair loses at most the sum of the two losses. Its input has even
exponent, so taking two more steps gives an even return time. -/

namespace TotalColoring.StoppedWalk.Kernel

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (h : Kernel A)

include h

theorem small_loss (x : V) {p ℓ : ℝ} {q : ℕ} (cap : ∀ i j, A i j ≤ p)
    (hq : 2 ≤ q) (steps : p < ((q : ℝ) - 1) * ℓ) :
    ∃ i : ℕ, i + 2 ≤ q ∧
      normSq (fun y => (A ^ (2 * i + 2)) y x) -
        normSq (A *ᵥ fun y => (A ^ (2 * i + 2)) y x) ≤ ℓ := by
  let e (n : ℕ) := (A ^ (2 * n)) x x
  let B (i : ℕ) := e (2 * i + 1)
  have mono : Antitone e := h.even_antitone x
  have choice : ∃ i ∈ range (q - 1), B i - B (i + 1) ≤ ℓ := by
    by_contra! no
    have total := sum_le_sum (s := range (q - 1)) fun i hi => (no i hi).le
    rw [sum_range_sub', sum_const, nsmul_eq_mul, card_range,
      Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one] at total
    have initial : B 0 ≤ p := h.power_cap cap 1 x x
    have final : 0 ≤ B (q - 1) := (h.power _).nn x x
    linarith only [steps, total, initial, final]
  obtain ⟨i, hi, low⟩ := choice
  refine ⟨i, by have := mem_range.mp hi; omega, ?_⟩
  have next : (A *ᵥ fun y => (A ^ (2 * i + 2)) y x) =
      fun y => (A ^ (2 * (i + 1) + 1)) y x := by
    rw [show 2 * (i + 1) + 1 = 2 * i + 2 + 1 by omega, pow_succ' A (2 * i + 2)]
    rfl
  rw [next, ← h.diag_even, ← h.diag_even]
  exact (sub_le_sub (mono (show 2 * i + 1 ≤ 2 * i + 2 by omega)) le_rfl).trans low

end TotalColoring.StoppedWalk.Kernel
