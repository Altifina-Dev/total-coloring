import TotalColoring.FlowSimpleStep

/-! Section 7. A slice with k internal jumps has k+1 matching steps.
Prefixing one jump yields exactly k+1 pairs. During the induction the
visited set grows by at most two vertices per pair. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {M A R K : Matrix V V ℝ}

theorem slice_power (hm : Kernel M) (ha : Kernel A) (k : ℕ) :
    Below (slice M A k) (M * (A * M)^k) := by
  induction k with
  | zero =>
    rw [slice, pow_zero, mul_one]
    exact fun B x y => ⟨avoid_nonneg hm B x y, avoid_le hm B x y⟩
  | succ k ih =>
    rw [slice, pow_succ', Matrix.mul_assoc A M]
    exact ih.next hm ha

theorem pair_slice_bound (hm : Kernel M) (ha : Kernel A) (k : ℕ) (B : Finset V) (x y : V) :
    (A * slice M A k B) x y ≤ ((A * M) ^ (k + 1)) x y := by
  rw [pow_succ', Matrix.mul_assoc A M, Matrix.mul_apply, Matrix.mul_apply]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (slice_power hm ha k B z y).2 (ha.nn x z)

private theorem pair_slice_zero (M A : Matrix V V ℝ) (B : Finset V) (x : V) :
    ∑ y, (A * slice M A 0 B) x y = ∑ z, A x z * ∑ w, avoid M B z w * 1 := by
  simp only [slice, base, Matrix.mul_apply, Matrix.of_apply, mul_one, mul_sum]
  exact sum_comm

private theorem pair_slice_succ (M A : Matrix V V ℝ) (k : ℕ) (B : Finset V) (x : V) :
    ∑ y, (A * slice M A (k + 1) B) x y =
      ∑ z, A x z * ∑ w, avoid M B z w *
        ∑ y, (A * slice M A k (insert z (insert w B))) w y := by
  have eq (z y : V) : slice M A (k + 1) B z y =
      ∑ w, avoid M B z w * (A * slice M A k (insert z (insert w B))) w y := by
    simp only [slice, front, Matrix.of_apply, Matrix.mul_apply, mul_sum, mul_assoc]
  have outer (y : V) : (A * slice M A (k + 1) B) x y =
      ∑ z, A x z * slice M A (k + 1) B z y := Matrix.mul_apply
  simp only [outer, eq, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

namespace JumpData

variable {S : Finset V} {σ t δ b p : ℝ} {good : V → Prop}
    (h : JumpData S M R K good σ t δ b p)

include h

theorem pair_slice_lower (cap : ∀ x y, (R + K) x y ≤ p) {k n : ℕ}
    (B : Finset V) (size : B.card + 2 * k ≤ 2 * n) (x : V) :
    1 - ((k : ℝ) + 1) * (2 * δ + b * p + 4 * p * n) ≤
      ∑ y, ((R + K) * slice M (R + K) k B) x y := by
  have pn := h.cap_nn
  induction k generalizing B x with
  | zero =>
    rw [pair_slice_zero]
    have bound : (B.card : ℝ) ≤ 2 * n := by exact_mod_cast (show B.card ≤ 2 * n by omega)
    refine le_trans ?_ (h.pair_step_avoid cap B x (f := fun _ _ => 1) (r := 0)
      le_rfl (fun _ _ => by simp))
    rw [Nat.cast_zero]
    linarith only [mul_le_mul_of_nonneg_left bound pn]
  | succ k ih =>
    let r := ((k : ℝ) + 1) * (2 * δ + b * p + 4 * p * n)
    have rn : 0 ≤ r := by
      have bn := h.count_nn
      have dn := h.deficit
      unfold r
      positivity
    have step (z w : V) : 1 - r ≤
        ∑ y, ((R + K) * slice M (R + K) k (insert z (insert w B))) w y := by
      apply ih
      have le := card_insert_le z (insert w B)
      have le' := card_insert_le w B
      omega
    rw [pair_slice_succ, Nat.cast_succ]
    refine le_trans ?_ (h.pair_step_avoid cap B x rn step)
    have bound : (B.card : ℝ) ≤ 2 * n := by exact_mod_cast (show B.card ≤ 2 * n by omega)
    unfold r
    linarith only [mul_le_mul_of_nonneg_left bound pn]

end JumpData
end TotalColoring.StoppedWalk
