import TotalColoring.FlowAvoidTrace

/-! The weight lost to fixed transfers is symmetric between real ends.
Restrict both transition kernels, keeping the terminal test unchanged. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] {S : Finset V} {n : ℕ} {T τ : ℝ}
    (D : System C S n T τ) (H : Transfers V C)

omit [DecidableEq V] in
private theorem mask_kernel {A : Matrix V V ℝ} (ha : Kernel A) (m : V → V → Prop)
    (flip : ∀ x y, m x y ↔ m y x) : Kernel (mask A m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [mask, Matrix.of_apply]
    split
    · exact le_rfl
    · exact ha.nn x y
  · ext x y
    simp only [mask, Matrix.transpose_apply, Matrix.of_apply, flip y x, ha.flip y x]
  · intro x
    refine le_trans (sum_le_sum fun y _ => ?_) (ha.row x)
    simp only [mask, Matrix.of_apply]
    split
    · exact ha.nn x y
    · exact le_rfl

def avoidWeights (c : C) (x y : V) (r : Route V n) :=
  if H.badRoute (c, x, y, r) then D.weights c x y r else 0

private theorem avoid_entry (c : C) (x y : V) :
    mass (D.avoidWeights H) c x y = mass D.weights c x y -
      if eligible S (D.M c) (D.R c) (D.K c) D.σ D.t n T x y then
        simpleKept (mask (D.M c) (H.touch c))
          (mask (damped (D.R c) (D.K c) D.σ D.t) H.insertedAt) n ∅ x y *
            rate S (D.R c) D.σ D.t y
      else 0 := by
  by_cases ok : eligible S (D.M c) (D.R c) (D.K c) D.σ D.t n T x y
  · rw [ite_eq_left ok, exact_paths, ← Fin.sum_univ_eq_sum_range, mass, mass,
      Fintype.sum_sigma, Fintype.sum_sigma]
    simp only [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [avoidWeights, H.badRoute_iff, weight_mask]
    simp only [weights, pathWeight, ite_eq_left ok]
    split <;> simp
  · simp [avoidWeights, mass, weights, pathWeight, ok]

theorem avoid_symmetric (c : C) (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
    mass (D.avoidWeights H) c x y = mass (D.avoidWeights H) c y x := by
  have k := D.kernels c
  have left := mask_kernel k.matching (H.touch c) (fun u v => or_comm)
  have right := mask_kernel k.reduced H.insertedAt H.inserted_symm
  have swap := congrArg (fun A : Matrix V V ℝ => A y x) (simple_symmetric left right n ∅)
  simp only [Matrix.transpose_apply] at swap
  rw [D.avoid_entry H, D.avoid_entry H, D.symmetric c x hx y hy]
  simp only [eligible, k.symmetric_on n hx hy, hx, hy, swap, rate, ite_true]

end
end TotalColoring.Oriented.System
