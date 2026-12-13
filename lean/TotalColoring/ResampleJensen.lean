import TotalColoring.EfronStein
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Section 3. Apply finite Jensen to the second run while holding the
first run fixed. All single-coordinate changes can use that same run. -/

namespace TotalColoring.Selection
open Finset

namespace Law

private theorem supporting_line {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ b : ℝ, 0 ≤ b → a ^ k + t * (b - a) ≤ b ^ k := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht, line⟩ := ih
    refine ⟨a ^ k + t * a, add_nonneg (pow_nonneg ha k) (mul_nonneg ht ha), ?_⟩
    intro b hb
    rw [pow_succ, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right (line b hb) hb, mul_nonneg ht (sq_nonneg (b - a))]

theorem pow_avg_le_avg_pow {Ω : Type} (μ : Law Ω) (F : Ω → ℝ) (k : ℕ) (hF : ∀ x, 0 ≤ F x) :
    μ.avg F ^ k ≤ μ.avg (fun x => F x ^ k) := by
  have pos : 0 ≤ μ.avg F :=
    sum_nonneg fun x hx => mul_nonneg (μ.nonneg x hx) (hF x)
  obtain ⟨t, _, line⟩ := supporting_line pos k
  have bound := μ.avg_le (fun x => line (F x) (hF x))
  rw [avg_add, avg_const, avg_mul, avg_sub, avg_const, sub_self, mul_zero, add_zero] at bound
  exact bound

end Law

namespace Source

variable {P A : Type} [DecidableEq P] [Fintype P] [Fintype A]

theorem psi_moment (D : Source P A) (f : (P → A) → ℝ) (k : ℕ) :
    D.law.avg (fun x => D.psi f x ^ k) ≤
      D.copies.avg (fun z => (∑ p, change f p z ^ 2) ^ k) := by
  unfold copies
  rw [Law.avg_tensor]
  apply D.law.avg_le
  intro x
  rw [psi, ← D.law.avg_sum univ (fun p y => change f p (x, y) ^ 2)]
  exact D.law.pow_avg_le_avg_pow _ k (fun y => sum_nonneg fun p _ => sq_nonneg _)

end Source
end TotalColoring.Selection
