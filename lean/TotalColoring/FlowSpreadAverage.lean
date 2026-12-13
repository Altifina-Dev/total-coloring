import TotalColoring.FlowSpreadYoung

/-! Average over positive numbers of jump and matching pairs.
Testing the endpoint distribution against a vector reduces to
successive matching and jump steps in reverse order. -/

namespace TotalColoring.StoppedWalk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def pairAverage (A M : Matrix V V ℝ) (n : ℕ) : Matrix V V ℝ :=
  (1 / (n : ℝ)) • ∑ i ∈ range n, (A * M) ^ (i + 1)

theorem pairAverage_apply (A M : Matrix V V ℝ) (n : ℕ) (x y : V) :
    pairAverage A M n x y = 1 / (n : ℝ) * ∑ i ∈ range n, ((A * M) ^ (i + 1)) x y := by
  have entry (k : ℕ) : (∑ i ∈ range k, (A * M) ^ (i + 1)) x y =
      ∑ i ∈ range k, ((A * M) ^ (i + 1)) x y := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, sum_range_succ, Matrix.add_apply, ih]
  rw [pairAverage, Matrix.smul_apply, smul_eq_mul, entry]

noncomputable def pairTest (A M : Matrix V V ℝ) (h : V → ℝ) (i : ℕ) :=
  M *ᵥ ((A * M) ^ i) *ᵥ h

@[simp] theorem pairTest_zero (A M : Matrix V V ℝ) (h : V → ℝ) :
    pairTest A M h 0 = M *ᵥ h := by rw [pairTest, pow_zero, one_mulVec]

theorem pairTest_succ (A M : Matrix V V ℝ) (h : V → ℝ) (i : ℕ) :
    pairTest A M h (i + 1) = M *ᵥ A *ᵥ pairTest A M h i := by
  rw [pairTest, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]
  rfl

namespace Kernel

variable {A M : Matrix V V ℝ} (hA : Kernel A) (hM : Kernel M)

include hA

theorem pairAverage_dot (M : Matrix V V ℝ) (f h : V → ℝ) (n : ℕ) :
    ((pairAverage A M n)ᵀ *ᵥ f) ⬝ᵥ h =
      1 / (n : ℝ) * ∑ i ∈ range n, pairTest A M h i ⬝ᵥ (A *ᵥ f) := by
  rw [mulVec_transpose, ← dotProduct_mulVec, pairAverage, smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  apply congrArg (fun z : ℝ => 1 / (n : ℝ) * z)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, add_mulVec, dotProduct_add, ih, pow_succ',
      ← mulVec_mulVec, ← mulVec_mulVec, hA.self_adjoint, dotProduct_comm (A *ᵥ f)]
    rfl

include hM

theorem pairTest_bound (h : V → ℝ) (i : ℕ) : normSq (pairTest A M h i) ≤ normSq h := by
  induction i with
  | zero => rw [pairTest_zero]; exact hM.contraction h
  | succ i ih =>
    rw [pairTest_succ]
    exact (hA.pair_contraction hM _).trans ih

end Kernel
end TotalColoring.StoppedWalk
