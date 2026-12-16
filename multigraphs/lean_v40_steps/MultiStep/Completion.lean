import MultiStep.Short
import MultiStep.Quotient

/-! Completing the actual transition matrix by a symmetric matrix
of shortcuts. Only vertices outside the paired cores use the given
row lower bound. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    (A B : I → Finset V) (S : Finset V) (R : Matrix V V ℝ)

def remain (R : Matrix V V ℝ) (x : V) := 1 - ∑ y, R x y

structure Zones (A B : I → Finset V) (S : Finset V) : Prop where
  ab : ∀ i, Disjoint (A i) (B i)
  dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j)
  cover : ∀ x, x ∉ S → ∃ i, x ∈ A i ∪ B i
  out : ∀ x ∈ S, ∀ i, x ∉ A i ∪ B i

def step := R + short A B (remain R)

theorem completion (z : Zones A B S) (h : Kernel R) {δ : ℝ}
    (live : ∀ x ∈ S, 1 - δ ≤ ∑ y, R x y)
    (pos : ∀ i, 0 < max (∑ x ∈ A i, remain R x) (∑ x ∈ B i, remain R x))
    (gap : ∀ i, |(∑ x ∈ A i, remain R x) - (∑ x ∈ B i, remain R x)| ≤
      δ * max (∑ x ∈ A i, remain R x) (∑ x ∈ B i, remain R x)) :
    Kernel (step A B R) ∧ ∀ x, 1 - δ ≤ ∑ y, step A B R x y := by
  have bn (x : V) : 0 ≤ remain R x := sub_nonneg.mpr (h.row x)
  have bu (x : V) : remain R x ≤ 1 :=
    sub_le_self _ (sum_nonneg fun y _ => h.nn x y)
  have both (x : V) :
      1 - δ ≤ ∑ y, step A B R x y ∧ ∑ y, step A B R x y ≤ 1 := by
    simp only [step, Matrix.add_apply, sum_add_distrib]
    by_cases hx : x ∈ S
    · simp only [short_outside A B _ (z.out x hx), sum_const_zero, add_zero]
      exact ⟨live x hx, h.row x⟩
    obtain ⟨i, hi⟩ := z.cover x hx
    have eq : ∑ y, R x y = 1 - remain R x := by simp [remain]
    rw [eq]
    rcases mem_union.mp hi with a | b
    · rw [short_row_left A B _ z.ab z.dis a]
      exact row_fraction (pos i) (gap i) (bn x) (bu x)
    · rw [short_row_right A B _ z.ab z.dis b]
      exact row_fraction_rev (pos i) (gap i) (bn x) (bu x)
  exact ⟨⟨fun x y => add_nonneg (h.nn x y) (short_nonneg A B _ bn x y),
    by rw [step, transpose_add, h.sym, short_sym], fun x => (both x).2⟩, fun x => (both x).1⟩

theorem step_live (z : Zones A B S) {x : V} (hx : x ∈ S) (y : V) :
    step A B R x y = R x y := by
  rw [step, Matrix.add_apply, short_outside A B _ (z.out x hx), add_zero]

end
end MultiTotal.Walk
