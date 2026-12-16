import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-!
# Moving free coordinates without changing the heavy rows

Restrict the matrix to the rows whose remaining weight exceeds the
column bound and to the coordinates strictly between the endpoints.
The restriction has more columns than rows, so its kernel supplies
a nonzero direction. Extend it by zero on the fixed coordinates.
-/

namespace MultiTotal.Division

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] (a : I → J → ℝ) {k : ℝ}

theorem direction (kn : 0 ≤ k) (sparse : ∀ j, ∑ i, |a i j| ≤ k)
    (F : Finset J) (live : F.Nonempty) :
    ∃ d : J → ℝ, (∃ j ∈ F, d j ≠ 0) ∧ (∀ j ∉ F, d j = 0) ∧
      ∀ i, k < ∑ j ∈ F, |a i j| → ∑ j, a i j * d j = 0 := by
  let H := univ.filter fun i => k < ∑ j ∈ F, |a i j|
  have few : H.card < F.card := by
    by_contra! h
    have nonempty : H.Nonempty := card_pos.mp ((card_pos.mpr live).trans_le h)
    have less : (∑ _i ∈ H, k) < ∑ i ∈ H, ∑ j ∈ F, |a i j| :=
      sum_lt_sum_of_nonempty nonempty fun _ hi => (mem_filter.mp hi).2
    rw [sum_comm] at less
    have upper : (∑ j ∈ F, ∑ i ∈ H, |a i j|) ≤ ∑ _j ∈ F, k := by
      refine sum_le_sum fun j _ => le_trans ?_ (sparse j)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ H) fun _ _ _ => abs_nonneg _
    apply (less.trans_le upper).not_ge
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) kn
  let M : Matrix ↥H ↥F ℝ := Matrix.of fun i j => a i.val j.val
  have large : Module.finrank ℝ (↥H → ℝ) < Module.finrank ℝ (↥F → ℝ) := by
    simpa only [Module.finrank_pi,Fintype.card_coe] using few
  obtain ⟨z,hz,nz⟩ := (Submodule.ne_bot_iff _).mp
    (M.mulVecLin.ker_ne_bot_of_finrank_lt large)
  let d (j : J) := if hj : j ∈ F then z ⟨j,hj⟩ else 0
  have inside (j : ↥F) : d j.val = z j := by simp [d,j.property]
  have outside (j : J) (hj : j ∉ F) : d j = 0 := by simp [d,hj]
  refine ⟨d,?_,outside,?_⟩
  · by_contra! zero
    exact nz (funext fun j => (inside j).symm.trans (zero j.val j.property))
  · intro i hi
    let r : ↥H := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have ker : (∑ j : ↥F, a i j.val * z j) = 0 :=
      congrFun (LinearMap.mem_ker.mp hz) r
    rw [← sum_subset (subset_univ F) (fun j _ hj => by rw [outside j hj,mul_zero])]
    refine (sum_attach F (fun j => a i j * d j)).symm.trans (Eq.trans ?_ ker)
    exact sum_congr rfl fun j _ => congrArg (a i j.val * ·) (inside j)

end MultiTotal.Division
