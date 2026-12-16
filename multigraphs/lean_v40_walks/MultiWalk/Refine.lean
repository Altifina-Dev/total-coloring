import TotalColoring.FlowAllocate
import Mathlib.Data.Fintype.BigOperators

/-! Distribute each route's allocated mass among its labels in proportion
to their walk weights. A route of weight zero receives no mass. -/

namespace MultiTotal.Walk

open Finset
noncomputable section

theorem refine_alloc {X Y R : Type} [Fintype Y] [Fintype R]
    {L : R → Type} [∀ r, Fintype (L r)] {S : Finset X} {w p : X → Y → R → ℝ} {u : ℝ}
    (alloc : TotalColoring.Flow.Allocated S w p u)
    (f : X → Y → (r : R) → L r → ℝ) (nn : ∀ x y r i, 0 ≤ f x y r i)
    (total : ∀ x y r, ∑ i, f x y r i = w x y r) :
    ∃ t, TotalColoring.Flow.Allocated S (fun x y (z : Σ r, L r) => f x y z.1 z.2) t u ∧
      (∀ x y r, ∑ i, t x y ⟨r,i⟩ = p x y r) ∧
      (∀ x y z, 0 < t x y z → 0 < p x y z.1 ∧ 0 < f x y z.1 z.2) := by
  let k (x : X) (y : Y) (r : R) := p x y r / w x y r
  let t (x : X) (y : Y) (z : Σ r, L r) := k x y z.1 * f x y z.1 z.2
  have wn (x y r) : 0 ≤ w x y r :=
    (sum_nonneg fun i _ => nn x y r i).trans_eq (total x y r)
  have kn (x y r) : 0 ≤ k x y r := div_nonneg (alloc.nn x y r) (wn x y r)
  have kb (x y r) : k x y r ≤ 2 := by
    rcases (wn x y r).eq_or_lt with hz | hp
    · simp [k, ← hz]
    exact (div_le_iff₀ hp).mpr (alloc.bound x y r)
  have fibre (x y r) : ∑ i, t x y ⟨r,i⟩ = p x y r := by
    simp only [t, ← mul_sum, total]
    rcases (wn x y r).eq_or_lt with hz | hp
    · rw [← hz, mul_zero]
      linarith only [hz, alloc.nn x y r, alloc.bound x y r]
    exact div_mul_cancel₀ _ hp.ne'
  have marginal (x y) : ∑ z, t x y z = ∑ r, p x y r := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun r _ => fibre x y r
  refine ⟨t, ⟨?_, ?_, ?_, ?_, ?_⟩, fibre, ?_⟩
  · exact fun x y z => mul_nonneg (kn x y z.1) (nn x y z.1 z.2)
  · exact fun x y z => mul_le_mul_of_nonneg_right (kb x y z.1) (nn x y z.1 z.2)
  · intro x hx y z
    simp [t, k, alloc.off x hx]
  · intro x hx
    exact (sum_congr rfl fun y _ => marginal x y).trans (alloc.row x hx)
  · intro y
    exact (sum_congr rfl fun x _ => marginal x y).trans_le (alloc.col y)
  · intro x y z pos
    refine ⟨?_, pos_of_mul_pos_right pos (kn x y z.1)⟩
    rcases (alloc.nn x y z.1).eq_or_lt with hz | hp
    · simp [t, k, ← hz] at pos
    exact hp

end
end MultiTotal.Walk
