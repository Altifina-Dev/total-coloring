import MultiWalk.Flow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-! A route records the two endpoints of every jump. Pulling out
their weights leaves the matching probabilities and the checks for
repeated vertices. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {n : ℕ}

def endpoints (x : V) (r : PairRoute V n) : Jumps V (r.1.val + 1) :=
  Fin.cons (x,r.2.1) r.2.2

def coefficient (M : Matrix V V ℝ) (x y : V) (r : PairRoute V n) : ℝ :=
  1 / (n : ℝ) * weight M (Matrix.of fun _ _ => 1) r.1.val {x} r.2.1 y r.2.2

theorem jump_product (M A : Matrix V V ℝ) (k : ℕ) (B : Finset V) (x y : V)
    (j : Jumps V k) :
    weight M A k B x y j = weight M (Matrix.of fun _ _ => 1) k B x y j *
      ∏ i, A (j i).1 (j i).2 := by
  induction k generalizing B x with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight,weight,ih,Fin.prod_univ_succ]
    simp only [Fin.tail, Matrix.of_apply]
    ring

theorem route_product (M A : Matrix V V ℝ) (x y : V) (r : PairRoute V n) :
    pairWeight A M n x y r = coefficient M x y r *
      ∏ i, A (endpoints x r i).1 (endpoints x r i).2 := by
  rw [pairWeight,jump_product,coefficient,Fin.prod_univ_succ]
  simp only [endpoints,Fin.cons_zero,Fin.cons_succ]
  ring

theorem coefficient_nn [Fintype V] {M : Matrix V V ℝ} (hm : Kernel M)
    (x y : V) (r : PairRoute V n) : 0 ≤ coefficient M x y r := by
  have pos (k : ℕ) (B : Finset V) (v : V) (j : Jumps V k) :
      0 ≤ weight M (Matrix.of fun _ _ => 1) k B v y j := by
    induction k generalizing B v with
    | zero => exact avoid_nonneg hm B v y
    | succ k ih =>
      rw [weight]
      exact mul_nonneg (mul_nonneg (avoid_nonneg hm _ _ _) zero_le_one) (ih _ _ _)
  exact mul_nonneg (by positivity) (pos _ _ _ _)

end
end MultiTotal.Walk
