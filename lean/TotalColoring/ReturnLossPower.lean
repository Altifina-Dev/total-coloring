import TotalColoring.Energy

/-! Powers of a symmetric substochastic matrix. The even return
probabilities are squared column norms and decrease with the exponent. -/

namespace TotalColoring.StoppedWalk.Kernel

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (h : Kernel A)

include h

theorem power (n : ℕ) : Kernel (A ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨fun x y => by rw [Matrix.one_apply]; split <;> simp,
      transpose_one, fun x => by simp [Matrix.one_apply]⟩
  | succ n ih =>
    rw [pow_succ']
    refine ⟨fun x y => sum_nonneg fun z _ => mul_nonneg (h.nn x z) (ih.nn z y), ?_, ?_⟩
    · rw [transpose_mul, ih.sym, h.sym, ← pow_succ, ← pow_succ']
    · intro x
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      refine le_trans (sum_le_sum ?_) (h.row x)
      intro z _
      rw [← mul_sum]
      exact mul_le_of_le_one_right (h.nn x z) (ih.row z)

theorem diag_even (x : V) (n : ℕ) :
    (A ^ (2 * n)) x x = normSq (fun y => (A ^ n) y x) := by
  rw [two_mul, pow_add, Matrix.mul_apply, normSq]
  exact sum_congr rfl fun y _ => by rw [(h.power n).flip x y, sq]

theorem even_antitone (x : V) : Antitone (fun n : ℕ => (A ^ (2 * n)) x x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [h.diag_even, h.diag_even, pow_succ']
  exact h.contraction (fun y => (A ^ n) y x)

theorem power_cap {p : ℝ} (cap : ∀ x y, A x y ≤ p) (n : ℕ) (x y : V) :
    (A ^ (n + 1)) x y ≤ p := by
  have hp := (h.nn x y).trans (cap x y)
  rw [pow_succ, Matrix.mul_apply]
  refine le_trans ?_ (mul_le_of_le_one_left hp ((h.power n).row x))
  rw [sum_mul]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (cap z y) ((h.power n).nn x z)

end TotalColoring.StoppedWalk.Kernel
