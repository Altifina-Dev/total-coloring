import TotalColoring.FlowSimpleVisit

/-! Section 7. A directed first jump has just one possible
start. After fixing the first landing, summing over the entire
continuation costs at most one unit per length. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {M A : Matrix V V ℝ} {n : ℕ} {p : ℝ}

theorem pair_land (hm : Kernel M) (ha : Kernel A) (cap : ∀ x y, A x y ≤ p)
    (μ : V → V → PairRoute V n → ℝ)
    (dom : ∀ x y r, μ x y r ≤ 2 * pairWeight A M n x y r) (x v : V) :
    (∑ y, ∑ r : PairRoute V n, if r.2.1 = v then μ x y r else 0) ≤ 2 * p := by
  refine (pair_group μ dom x (fun _ r => r.2.1 = v)).trans ?_
  apply pair_average_bound ((ha.nn x v).trans (cap x v))
  intro i
  have eq (z : V) :
      (∑ y, ∑ j : Jumps V i.val, if z = v then weight M A i.val {x} z y j else 0) =
        if z = v then sliceRow M A i.val {x} z else 0 := by
    by_cases hit : z = v <;> simp [hit, sum_weight, sliceRow]
  simp only [eq, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  exact (mul_le_of_le_one_right (ha.nn x v) (sliceRow_le hm ha _ _ _)).trans (cap x v)

theorem pair_start (hm : Kernel M) (ha : Kernel A) (cap : ∀ x y, A x y ≤ p)
    (T : Finset V) (μ : V → V → PairRoute V n → ℝ)
    (dom : ∀ x y r, μ x y r ≤ 2 * pairWeight A M n x y r) (u v : V) :
    (∑ x ∈ T, ∑ y, ∑ r : PairRoute V n, if x = u ∧ r.2.1 = v then μ x y r else 0) ≤
      if u ∈ T then 2 * p else 0 := by
  calc
    _ ≤ ∑ x ∈ T, if x = u then 2 * p else 0 := by
      apply sum_le_sum
      intro x _
      by_cases eq : x = u
      · simpa only [eq, true_and, ite_true] using pair_land hm ha cap μ dom u v
      · simp [eq]
    _ = _ := by rw [sum_ite_eq']

end TotalColoring.StoppedWalk
