import TotalColoring.ReturnLossLevel
import TotalColoring.ReturnLossStep

/-! Section 7, Step 1. Control the return probability at a given
vertex using its jump mass into sets with small cuts. -/

namespace TotalColoring.StoppedWalk.Kernel

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (h : Kernel A)

include h

theorem return_bound (x : V) (W : Finset V) {a N c k p b ℓ : ℝ} {q : ℕ}
    (ha : 0 < a) (hn : 0 < N) (hc : 0 < c) (enough : 4 ≤ a * N)
    (cap : ∀ i j, A i j ≤ p) (hq : 2 ≤ q) (steps : p < ((q : ℝ) - 1) * ℓ)
    (small : N * (4 * ℓ) < (a / 2 * c) ^ 2)
    (cuts : ∀ U : Finset V, (U.card : ℝ) ≤ N → k ≤ ((U ∩ W).card : ℝ) → c ≤ cut A U)
    (light : ∀ U : Finset V, (U.card : ℝ) ≤ N → ((U ∩ W).card : ℝ) < k →
      cut A U ≤ c → ∑ y ∈ U, A x y ≤ b) :
    (A ^ (2 * q)) x x ≤ a + p * b := by
  obtain ⟨i, early, low⟩ := h.small_loss x cap hq steps
  let f (y : V) := (A ^ (2 * i + 2)) y x
  have pos (y : V) : 0 ≤ f y := (h.power _).nn y x
  have mass : ∑ y, f y ≤ 1 := by
    simpa only [f, (h.power (2 * i + 2)).flip x] using (h.power (2 * i + 2)).row x
  have loss_le : N * (4 * (normSq f - normSq (A *ᵥ f))) < (a / 2 * c) ^ 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left low (by norm_num)) hn.le) small
  obtain ⟨U, size, few, outside⟩ := h.low_cut_level ha hn hc enough pos mass loss_le
  have bound := light U size (lt_of_not_ge fun big => few.not_ge (cuts U size big)) few.le
  have hp := (h.nn x x).trans (cap x x)
  have all (y : V) : (A *ᵥ f) y ≤ p := by
    have le := h.power_cap cap (2 * i + 2) y x
    rw [pow_succ' A (2 * i + 2)] at le
    exact le
  have on : ∑ y ∈ U, A x y * (A *ᵥ f) y ≤ p * b := by
    rw [mul_comm p b]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right bound hp)
    rw [sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (all y) (h.nn x y)
  have off : ∑ y ∈ Uᶜ, A x y * (A *ᵥ f) y ≤ a := by
    have rows : ∑ y ∈ Uᶜ, A x y ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => h.nn x y).trans (h.row x)
    refine le_trans ?_ (mul_le_of_le_one_left ha.le rows)
    rw [sum_mul]
    exact sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (outside y (mem_compl.mp hy)) (h.nn x y)
  refine (h.even_antitone x early).trans ?_
  change (A ^ (2 * (i + 2))) x x ≤ a + p * b
  rw [show 2 * (i + 2) = 2 * i + 2 + 1 + 1 by omega, pow_succ' A (2 * i + 2 + 1),
    pow_succ' A (2 * i + 2), Matrix.mul_apply, ← sum_compl_add_sum U]
  exact add_le_add off on

end TotalColoring.StoppedWalk.Kernel
