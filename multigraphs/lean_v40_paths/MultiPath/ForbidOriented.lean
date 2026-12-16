import MultiPath.Forbid
import TotalColoring.RouteMenu

/-!
## Charging the forbidden names after identifying the two orientations

On real ends the mass lost to the names in D is symmetric. Indeed the
remaining trajectories use a symmetric jump matrix with the affected
entries set to zero. The acceptance and stopping tests are unchanged.
This permits the same choice of orientation for every test set D.
-/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk TotalColoring.Oriented
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem mask_jump {A : Matrix V V ℝ} (ha : Kernel A) (f : V → V → Prop)
    (sym : ∀ x y, f x y ↔ f y x) : Kernel (mask A f) := by
  constructor
  · intro x y
    simp only [mask, Matrix.of_apply]
    split
    · exact le_rfl
    · exact ha.nn x y
  · ext x y
    simp only [Matrix.transpose_apply, mask, Matrix.of_apply, sym y x, ha.flip y x]
  · intro x
    refine le_trans (sum_le_sum fun y _ => ?_) (ha.row x)
    simp only [mask, Matrix.of_apply]
    split
    · exact ha.nn x y
    · exact le_rfl

omit [Fintype V] in
private theorem mask_weight (M A : Matrix V V ℝ) (f : V → V → Prop)
    (n : ℕ) (x y : V) (w : Jumps V n) :
    weight M (mask A f) n ∅ x y w =
      if ∃ k, f (w k).1 (w k).2 then 0 else weight M A n ∅ x y w := by
  simpa only [mask_empty, hits_jump] using
    weight_mask M A (fun _ _ => False) f n ∅ x y w

variable [Fintype E] [DecidableEq E] {S : Finset V} {m : ℕ} {T τ : ℝ}
    (X : System C S m T τ) (G : Graph V E) (R F : Finset E) (u : ℝ) (D : Finset E)

def forbidWeight (j : C) (x y : V) (r : Route V m) : ℝ :=
  if ∃ k, ∃ e ∈ D, pick G R F u (X.K j) (r.2 k).1 (r.2 k).2 = some e
  then X.weights j x y r else 0

private theorem forbid_entry (j : C) (x y : V) :
    mass (forbidWeight X G R F u D) j x y = mass X.weights j x y -
      if eligible S (X.M j) (X.R j) (X.K j) X.σ X.t m T x y then
        simpleKept (X.M j) (mask (damped (X.R j) (X.K j) X.σ X.t)
          (fun v w => ∃ e ∈ D, pick G R F u (X.K j) v w = some e)) m ∅ x y *
            rate S (X.R j) X.σ X.t y
      else 0 := by
  by_cases ok : eligible S (X.M j) (X.R j) (X.K j) X.σ X.t m T x y
  · rw [ite_eq_left ok, exact_paths, ← Fin.sum_univ_eq_sum_range, mass, mass,
      Fintype.sum_sigma, Fintype.sum_sigma]
    simp only [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_
    simp only [forbidWeight, System.weights, pathWeight, ite_eq_left ok, mask_weight]
    split <;> simp
  · simp [forbidWeight, mass, System.weights, pathWeight, ok]

theorem forbid_symmetric (j : C) (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
    mass (forbidWeight X G R F u D) j x y = mass (forbidWeight X G R F u D) j y x := by
  have data := X.kernels j
  have masked := mask_jump data.reduced
    (fun v w => ∃ e ∈ D, pick G R F u (X.K j) v w = some e)
    (fun v w => by rw [pick_symm G R F u (X.K j) v w])
  have flip := congrArg (fun A : Matrix V V ℝ => A y x)
    (simple_symmetric data.matching masked m ∅)
  simp only [Matrix.transpose_apply] at flip
  rw [forbid_entry, forbid_entry, X.symmetric j x hx y hy]
  simp only [eligible, data.symmetric_on m hx hy, hx, hy, flip, rate, ite_true]

theorem forbid_real_row [Fintype C] [DecidableEq C] (j : C)
    (N : Node V C (Route V m) → Finset (Node V C (Route V m)))
    {d : ℝ} (hd : 0 ≤ d) (fee : ∀ x, ((G.star D x).card : ℝ) ≤ d) (x : V) (hx : x ∈ S) :
    (∑ q ∈ (incidence S N).row (.inl x) j,
      if ∃ k, ∃ e ∈ D,
        pick G R F u (X.K q.1) (q.2.2.2.2 k).1 (q.2.2.2.2 k).2 = some e
      then full S X.weights q else 0) ≤ ((m : ℝ) + 1) * d * X.p := by
  refine le_trans (le_of_eq ?_) (forbid_row X j G R F u D hd fee x)
  refine Eq.trans ?_ (real_row S N (forbidWeight X G R F u D)
    (forbid_symmetric X G R F u D) x hx j)
  refine sum_congr rfl fun q _ => ?_
  unfold full forbidWeight
  split_ifs <;> rfl

end
end MultiTotal.Walk
