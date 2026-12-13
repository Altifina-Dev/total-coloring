import TotalColoring.DivideSumBlocks
import TotalColoring.SelectionCovariance

/-! Convert a nonnegative test into finitely many hit counts.
A hit on level j is charged at most twice its actual weight. -/

namespace TotalColoring.Flow

open Finset Divide Selection
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A]

def band (w : I → A → ℝ) (j : ℕ) (i : I) (a : A) :=
  (i,a) ∈ block (Function.uncurry w) j

def mean (D : Source I A) (w : I → A → ℝ) := ∑ i, ∑ a, w i a * D.atom i a

def rate (D : Source I A) (w : I → A → ℝ) (j : ℕ) :=
  ∑ i, ∑ a, if band w j i a then D.atom i a else 0

def stop (w : I → A → ℝ) (n : ℕ) :=
  ∀ j, n ≤ j → block (Function.uncurry w) j = ∅

variable {w : I → A → ℝ} {n : ℕ}

theorem levels (hw : ∀ i a, 0 ≤ w i a ∧ w i a ≤ 1) (cut : stop w n)
    (f : I → A → ℝ) (off : ∀ i a, w i a = 0 → f i a = 0) :
    ∑ j ∈ range n, ∑ i, ∑ a, (if band w j i a then f i a else 0) = ∑ i, ∑ a, f i a := by
  have eq (j : ℕ) :
      ∑ i, ∑ a, (if band w j i a then f i a else 0) =
        ∑ x ∈ block (Function.uncurry w) j, Function.uncurry f x := by
    let B := block (Function.uncurry w) j
    calc
      _ = ∑ x : I × A, if x ∈ B then Function.uncurry f x else 0 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
        by_cases hit : (i,a) ∈ B <;> simp [band, ← show B = block (Function.uncurry w) j from rfl, hit]
      _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [sum_congr rfl (fun j _ => eq j), sum_blocks (w := Function.uncurry w)
    (fun x => hw x.1 x.2) cut (Function.uncurry f) (fun x => off x.1 x.2), Fintype.sum_prod_type]
  rfl

variable (D : Source I A)

theorem rates (hw : ∀ i a, 0 ≤ w i a ∧ w i a ≤ 1) (cut : stop w n) :
    ∑ j ∈ range n, (1/2 : ℝ)^j * rate D w j ≤ 2 * mean D w := by
  unfold mean
  rw [← levels hw cut (fun i a => w i a * D.atom i a) (fun i a h => by rw [h,zero_mul]),
    mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold rate
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun a _ => ?_
  by_cases hit : band w j i a
  · have low : (1/2 : ℝ)^j / 2 < w i a := (mem_block.mp hit).1
    simp only [ite_eq_left hit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [low]) (D.nonneg _ _)
  simp [hit]

theorem rate_nn (w : I → A → ℝ) (j : ℕ) : 0 ≤ rate D w j :=
  sum_nonneg fun i _ => sum_nonneg fun a _ => by
    split
    · exact D.nonneg _ _
    exact le_rfl

theorem hits (hw : ∀ i a, 0 ≤ w i a ∧ w i a ≤ 1) (cut : stop w n) (x : I → A) :
    ∑ i, w i (x i) ≤
      ∑ j ∈ range n, (1/2 : ℝ)^j * ((univ.filter fun i => band w j i (x i)).card : ℝ) := by
  have eq : ∑ i, w i (x i) =
      ∑ i, ∑ a, if a = x i then w i a else 0 := by simp
  rw [eq, ← levels hw cut (fun i a => if a = x i then w i a else 0)
    (fun i a h => by simp [h])]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun i _ => ?_
  rw [sum_eq_single (x i)]
  · simp only [ite_true]
    by_cases h : band w j i (x i)
    · rw [ite_eq_left h, ite_eq_left h]
      exact (mem_block.mp h).2
    simp [h]
  · intro a _ ne
    simp [ne]
  · simp

end
end TotalColoring.Flow
