import MultiSplit.SignMotion
import MultiSplit.SignBox
import Mathlib.Algebra.BigOperators.Field

/-!
# An exact half with weighted tests in Lemma 14.2

An edge may occur in several tests, but all its test coefficients
together have absolute weight at most k. Tests vanish on the edges
internal to X. The construction permits arbitrary parallel copies.
-/

namespace MultiTotal.Division

open Finset TotalColoring.Split
open scoped Classical

variable {W E T : Type} [Fintype T] [DecidableEq W] [DecidableEq E]

theorem weighted_half (l r : E → W) (apart : ∀ e f, l e ≠ r f)
    (X : Finset W) (A : Finset E) (even : ∀ x ∈ X, Even (deg (incidence l r) A x))
    (a : T → E → ℝ) {k : ℝ} (kn : 0 ≤ k) (sparse : ∀ e ∈ A, ∑ i, |a i e| ≤ k)
    (zero : ∀ e ∈ A, l e ∈ X → r e ∈ X → ∀ i, a i e = 0) :
    ∃ U ⊆ A, (∀ x ∈ X, 2 * deg (incidence l r) U x = deg (incidence l r) A x) ∧
      ∀ i, |(∑ e ∈ U, a i e) - (∑ e ∈ A, a i e) / 2| ≤ 2*k := by
  let R := incidence l r
  let P (p : E → ℝ) := ∀ x ∈ X, (∑ e ∈ A.filter (R x), p e) = (deg R A x:ℝ)/2
  have start : P (fun _ => 1/2) := by
    intro x _
    rw [sum_const,nsmul_eq_mul,deg]
    ring
  obtain ⟨p,bits,_,balance,bound⟩ :=
    Half.binary_round A a P (show 0 ≤ 2*k by linarith) (by
      intro F sub live u box ends good
      obtain ⟨d,nz,fixed,rows,null⟩ :=
        Half.motion l r apart X A even a kn sparse zero F sub live u box ends good
      refine ⟨d,nz,fixed,?_,null⟩
      intro t x hx
      rw [sum_add_distrib,← mul_sum,rows x hx,mul_zero,add_zero]
      exact good x hx)
      A (Subset.refl _) (fun _ => 1/2) (by intro _ _; norm_num)
      (fun _ he h => (h he).elim) start
  let U := A.filter fun e => p e = 1
  refine ⟨U,filter_subset _ _,?_,?_⟩
  · intro x hx
    have eq : U.filter (R x) = (A.filter (R x)).filter fun e => p e = 1 := by
      ext e
      simp only [U,mem_filter]
      tauto
    have count : (∑ e ∈ A.filter (R x), p e) = (deg R U x:ℝ) := by
      rw [deg,eq]
      exact Half.bit_sum _ p fun e he => bits e (mem_filter.mp he).1
    have exact_half : (2:ℝ) * deg R U x = deg R A x := by linarith only [count,balance x hx]
    exact_mod_cast exact_half
  · intro i
    have eq : (∑ e ∈ U, a i e) - (∑ e ∈ A, a i e)/2 =
        ∑ e ∈ A, a i e * (p e - 1/2) := by
      rw [show U = A.filter fun e => p e = 1 from rfl,sum_filter,sum_div,← sum_sub_distrib]
      refine sum_congr rfl fun e he => ?_
      rcases bits e he with h | h
      · rw [h,ite_eq_right zero_ne_one]
        ring
      · rw [h,ite_eq_left rfl]
        ring
    rw [eq]
    exact bound i

end MultiTotal.Division
