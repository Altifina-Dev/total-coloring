import TotalColoring.ReturnLossPower
import Mathlib.Tactic.FieldSimp

/-! Section 7. The three tests for the balancing step. The first
two measure overlap after one or q jumps. The third counts equal
assignments to exceptional cores. All three include the diagonal. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (S : Finset V) (E : V → Option (Finset V)) (d : ℕ) (γ L : ℝ) (q : ℕ)

noncomputable def triple (i : Fin 3) (x y : V) : ℝ :=
  if i = 0 then
    if x ∈ S ∧ y ∈ S then γ * d / 5 * (A ^ 2) x y else 0
  else if i = 1 then
    if x ∈ S ∧ y ∈ S ∧ E x = none ∧ E y = none then L * d * (A ^ (2*q)) x y else 0
  else
    if x ∈ S ∧ y ∈ S ∧ E x = E y ∧ E x ≠ none then 1 else 0

@[simp] theorem triple_zero (x y : V) :
    triple A S E d γ L q 0 x y =
      if x ∈ S ∧ y ∈ S then γ * d / 5 * (A ^ 2) x y else 0 := by
  simp only [triple, ↓reduceIte]

@[simp] theorem triple_one (x y : V) :
    triple A S E d γ L q 1 x y =
      if x ∈ S ∧ y ∈ S ∧ E x = none ∧ E y = none then L * d * (A ^ (2*q)) x y else 0 := by
  simp only [triple, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]

@[simp] theorem triple_two (x y : V) :
    triple A S E d γ L q 2 x y =
      if x ∈ S ∧ y ∈ S ∧ E x = E y ∧ E x ≠ none then 1 else 0 := by
  simp only [triple, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]

namespace Kernel

variable {A} (h : Kernel A)

include h

theorem even_cross (x y : V) (n : ℕ) {p : ℝ}
    (left : (A ^ (2*n)) x x ≤ p) (right : (A ^ (2*n)) y y ≤ p) :
    (A ^ (2*n)) x y ≤ p := by
  rw [h.diag_even, normSq] at left right
  have le : 2 * (A ^ (2*n)) x y ≤
      ∑ z, ((A ^ n) z x ^ 2 + (A ^ n) z y ^ 2) := by
    rw [two_mul n, pow_add, Matrix.mul_apply, mul_sum]
    apply sum_le_sum
    intro z _
    rw [(h.power n).flip x z]
    linarith only [sq_nonneg ((A ^ n) z x - (A ^ n) z y)]
  rw [sum_add_distrib] at le
  linarith only [left, right, le]

theorem triple_symm (i : Fin 3) (x y : V) :
    triple A S E d γ L q i x y = triple A S E d γ L q i y x := by
  unfold triple
  split
  · simp only [and_comm, (h.power 2).flip x y]
  split
  · have eq : (x ∈ S ∧ y ∈ S ∧ E x = none ∧ E y = none) ↔
        (y ∈ S ∧ x ∈ S ∧ E y = none ∧ E x = none) := by tauto
    simp only [eq, (h.power (2*q)).flip x y]
  · have eq : (x ∈ S ∧ y ∈ S ∧ E x = E y ∧ E x ≠ none) ↔
        (y ∈ S ∧ x ∈ S ∧ E y = E x ∧ E y ≠ none) := by
      constructor
      · rintro ⟨hx, hy, e, ne⟩
        exact ⟨hy, hx, e.symm, e ▸ ne⟩
      · rintro ⟨hy, hx, e, ne⟩
        exact ⟨hx, hy, e.symm, e ▸ ne⟩
    simp only [eq]

theorem triple_nn (gp : 0 ≤ γ) (lp : 0 ≤ L) (i : Fin 3) (x y : V) :
    0 ≤ triple A S E d γ L q i x y := by
  unfold triple
  split
  · split
    · exact mul_nonneg (by positivity) ((h.power 2).nn x y)
    · exact le_rfl
  split
  · split
    · exact mul_nonneg (by positivity) ((h.power (2*q)).nn x y)
    · exact le_rfl
  · split <;> norm_num

theorem triple_range (dp : 0 < d) (gp : 0 < γ) (lp : 0 < L)
    (cap : ∀ x y, A x y ≤ 5 / (γ * d))
    (diag : ∀ x ∈ S, E x = none → (A ^ (2*q)) x x ≤ 1 / (L * d))
    (i : Fin 3) (x y : V) :
    0 ≤ triple A S E d γ L q i x y ∧ triple A S E d γ L q i x y ≤ 1 := by
  refine ⟨h.triple_nn S E d γ L q gp.le lp.le i x y, ?_⟩
  unfold triple
  split
  · split
    · exact (mul_le_mul_of_nonneg_left (h.power_cap cap 1 x y)
        (by positivity : 0 ≤ γ * d / 5)).trans_eq (by field_simp)
    · exact zero_le_one
  split
  · split
    next hit =>
      have upper := h.even_cross x y q (diag x hit.1 hit.2.2.1) (diag y hit.2.1 hit.2.2.2)
      exact (mul_le_mul_of_nonneg_left upper
        (by positivity : 0 ≤ L * d)).trans_eq (by field_simp)
    · exact zero_le_one
  · split <;> norm_num

end Kernel
end TotalColoring.StoppedWalk
