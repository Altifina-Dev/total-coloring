import TotalColoring.FlowSpreadYoung

/-! In the bilinear estimate the first term uses the q-step bound.
The remaining term telescopes over pairs of jumps and uses the
one-step bound. -/

namespace TotalColoring.StoppedWalk.Kernel

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {A M : Matrix V V ℝ}
    (hA : Kernel A) (hM : Kernel M) {q : ℕ} {u t : ℝ}

include hA

theorem spread_main (g f : V → ℝ) (last : normSq ((A ^ q) *ᵥ f) ≤ u) :
    4 * (((A ^ (2 * q)) *ᵥ g) ⬝ᵥ (A *ᵥ f)) ≤ normSq g + 4 * u := by
  have decay : normSq ((A ^ (2 * q)) *ᵥ (A *ᵥ f)) ≤ u := by
    rw [mulVec_mulVec, ← pow_succ, show 2 * q + 1 = q + 1 + q by omega,
      pow_add A (q + 1) q, ← mulVec_mulVec]
    exact ((hA.power _).contraction _).trans last
  rw [← (hA.power _).self_adjoint]
  linarith only [weighted_dot g ((A ^ (2 * q)) *ᵥ (A *ᵥ f)) 1 1, decay]

include hM

theorem spread_difference (g f : V → ℝ) (tp : 0 < t) (hu : 0 ≤ u)
    (first : (q : ℝ) ^ 2 * normSq (A *ᵥ f) ≤ t * u) :
    4 * (g ⬝ᵥ (A *ᵥ f) - ((A ^ (2 * q)) *ᵥ g) ⬝ᵥ (A *ᵥ f)) ≤
      t * (normSq g - normSq (M *ᵥ A *ᵥ g)) + 4 * u := by
  rcases Nat.eq_zero_or_pos q with rfl | qp
  · simp only [mul_zero, pow_zero, one_mulVec, sub_self]
    exact add_nonneg (mul_nonneg tp.le (sub_nonneg.mpr (hA.pair_contraction hM g)))
      (by positivity)
  let F (i : ℕ) := (A ^ (2 * i)) *ᵥ g
  let B (i : ℕ) := F i ⬝ᵥ (A *ᵥ f)
  have each (i : ℕ) :
      4 * t * q * (B i - B (i + 1)) ≤
        t ^ 2 * (normSq g - normSq (M *ᵥ A *ᵥ g)) + 4 * (q : ℝ) ^ 2 * normSq (A *ᵥ f) := by
    unfold B
    rw [← sub_dotProduct]
    exact (weighted_dot _ _ t q).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hA.pair_loss_power hM g i) (sq_nonneg t)) le_rfl)
  have total := sum_le_sum (s := range q) fun i _ => each i
  rw [← mul_sum, sum_range_sub', sum_const, nsmul_eq_mul, card_range] at total
  have start : B 0 = g ⬝ᵥ (A *ᵥ f) := by simp [B, F]
  rw [start] at total
  change 4 * (g ⬝ᵥ (A *ᵥ f) - B q) ≤ _
  have qp' : 0 < (q : ℝ) := Nat.cast_pos.mpr qp
  apply le_of_mul_le_mul_left _ (mul_pos tp qp')
  linarith only [total, mul_le_mul_of_nonneg_left first qp'.le]

theorem spread_step (g f : V → ℝ) (tp : 0 < t) (hu : 0 ≤ u)
    (last : normSq ((A ^ q) *ᵥ f) ≤ u)
    (first : (q : ℝ) ^ 2 * normSq (A *ᵥ f) ≤ t * u) :
    4 * (g ⬝ᵥ (A *ᵥ f)) ≤ normSq g + t * (normSq g - normSq (M *ᵥ A *ᵥ g)) + 8 * u := by
  linarith only [hA.spread_main g f last, hA.spread_difference hM g f tp hu first]

end TotalColoring.StoppedWalk.Kernel
