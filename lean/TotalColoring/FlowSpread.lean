import TotalColoring.FlowSpreadAverage
import TotalColoring.FlowSpreadStep

/-! Section 7, Step 3. Sum the losses of the successive test vectors
and test against the endpoint distribution itself. -/

namespace TotalColoring.StoppedWalk.Kernel

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {A M : Matrix V V ℝ}
    (hA : Kernel A) (hM : Kernel M) (f : V → ℝ) {n q : ℕ} {u : ℝ}

include hA hM

theorem pair_test_sum (hn : 0 < n) (hu : 0 ≤ u)
    (last : normSq ((A ^ q) *ᵥ f) ≤ u)
    (first : (q : ℝ) ^ 2 * normSq (A *ᵥ f) ≤ n * u) (h : V → ℝ) :
    4 * (((pairAverage A M n)ᵀ *ᵥ f) ⬝ᵥ h) ≤ 2 * normSq h + 8 * u := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let B (i : ℕ) := normSq (pairTest A M h i)
  have each (i : ℕ) : 4 * (pairTest A M h i ⬝ᵥ (A *ᵥ f)) ≤
      normSq h + n * (B i - B (i + 1)) + 8 * u := by
    unfold B
    rw [pairTest_succ]
    exact (hA.spread_step hM _ f np hu last first).trans
      (add_le_add (add_le_add (hA.pairTest_bound hM h i) le_rfl) le_rfl)
  have total := sum_le_sum (s := range n) fun i _ => each i
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_range_sub',
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_range] at total
  have start : B 0 ≤ normSq h := hA.pairTest_bound hM h 0
  have finish : 0 ≤ B n := sum_nonneg fun _ _ => sq_nonneg _
  rw [hA.pairAverage_dot]
  apply le_of_mul_le_mul_left _ np
  rw [mul_left_comm (n : ℝ) 4, ← mul_assoc (n : ℝ) (1 / (n : ℝ)),
    mul_one_div_cancel np.ne', one_mul]
  linarith only [total, mul_le_mul_of_nonneg_left start np.le, mul_nonneg np.le finish]

theorem pair_spread (hn : 0 < n) (hu : 0 ≤ u)
    (last : normSq ((A ^ q) *ᵥ f) ≤ u)
    (first : (q : ℝ) ^ 2 * normSq (A *ᵥ f) ≤ n * u) :
    normSq ((pairAverage A M n)ᵀ *ᵥ f) ≤ 4 * u := by
  have test := hA.pair_test_sum hM f hn hu last first ((pairAverage A M n)ᵀ *ᵥ f)
  rw [← normSq_dot] at test
  linarith only [test]

end TotalColoring.StoppedWalk.Kernel
