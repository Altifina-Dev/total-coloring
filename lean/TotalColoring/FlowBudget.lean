import TotalColoring.FlowLevels

/-! Hit budgets for weighted transfer tests. The allowance grows
linearly with the index of the dyadic block, so the cost charged
to an outcome decreases at least as fast as its weight. -/

namespace TotalColoring.Flow

open Finset Divide Selection
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A]

theorem series (m n : ℕ) :
    ∑ j ∈ range n, (1 / 2 : ℝ)^j * (j + m + 2 : ℝ) ≤ 2*m + 6 := by
  let f (j : ℕ) := (1/2 : ℝ)^j * (2*j + 2*m + 6)
  have step (j : ℕ) :
      (1/2 : ℝ)^j * (j + m + 2 : ℝ) = -f (j+1) - -f j := by
    unfold f
    rw [pow_succ]
    push_cast
    ring
  rw [sum_congr rfl (fun j _ => step j), sum_range_sub (fun j => -f j)]
  have init : f 0 = 2*m + 6 := by simp [f]
  have nn : 0 ≤ f n := by unfold f; positivity
  linarith only [init,nn]

def limit (m j : ℕ) (u : ℝ) : ℕ := ⌈16*u⌉₊ + j + m + 1

theorem limit_upper (m j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (limit m j u : ℝ) ≤ 16*u + (j + m + 2 : ℝ) := by
  unfold limit
  push_cast
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hu)]

theorem limit_lower (m j : ℕ) (u : ℝ) : 16*u ≤ (limit m j u : ℝ) := by
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold limit; omega))

variable {w : I → A → ℝ} {n : ℕ} (m : ℕ)

theorem charge (hw : ∀ i a, 0 ≤ w i a ∧ w i a ≤ 1) (n : ℕ) (i : I) (a : A) :
    (∑ j ∈ range n, if band w j i a then (1/2:ℝ)^(j+m+1) else 0) ≤
      (1/2:ℝ)^m * w i a := by
  by_cases h : 0 < w i a
  · obtain ⟨k,hk⟩ := exists_block (w := Function.uncurry w) (x := (i,a)) h (hw i a).2
    have low : (1/2 : ℝ)^k / 2 < w i a := (mem_block.mp hk).1
    have le : (1/2:ℝ)^(k+m+1) ≤ (1/2:ℝ)^m * w i a := by
      rw [pow_succ,pow_add]
      linarith only [mul_le_mul_of_nonneg_left low.le (show 0 ≤ (1/2:ℝ)^m by positivity)]
    calc
      _ ≤ ∑ j ∈ range n, if j = k then (1/2:ℝ)^(k+m+1) else 0 := by
        refine sum_le_sum fun j _ => ?_
        by_cases hit : band w j i a
        · rw [ite_eq_left hit, block_unique hit hk, ite_eq_left rfl]
        rw [ite_eq_right hit]
        split <;> positivity
      _ ≤ _ := by
        rw [sum_ite_eq']
        split
        · exact le
        exact mul_nonneg (by positivity) (hw i a).1
  have none (j : ℕ) : ¬ band w j i a :=
    fun h' => h (lt_trans (by positivity : (0:ℝ) < (1/2:ℝ)^j / 2) (mem_block.mp h').1)
  simpa only [ite_eq_right (none _), sum_const_zero] using
    mul_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ)^m) (hw i a).1

theorem budget (D : Source I A) (hw : ∀ i a, 0 ≤ w i a ∧ w i a ≤ 1) (cut : stop w n)
    (x : I → A) (ok : ∀ j < n,
      (univ.filter fun i => band w j i (x i)).card ≤ limit m j (rate D w j)) :
    ∑ i, w i (x i) ≤ 32 * mean D w + 2*m + 6 := by
  refine (hits hw cut x).trans ?_
  calc
    _ ≤ ∑ j ∈ range n, (16 * ((1/2:ℝ)^j * rate D w j) +
        (1/2:ℝ)^j * (j + m + 2 : ℝ)) := by
      refine sum_le_sum fun j hj => ?_
      have count := (Nat.cast_le (α := ℝ) |>.mpr (ok j (mem_range.mp hj))).trans
        (limit_upper m j (rate_nn D w j))
      exact (mul_le_mul_of_nonneg_left count (show (0:ℝ) ≤ (1/2:ℝ)^j by positivity)).trans_eq
        (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      linarith only [rates D hw cut, series m n]

end
end TotalColoring.Flow
