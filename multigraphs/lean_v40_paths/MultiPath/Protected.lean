import MultiWalk.Delete
import TotalColoring.Telescope

/-! The stopped paths will use only unprotected reserve names.
Cut loss is at most the sum of the costs at the tested vertices.
The shortcuts stay unchanged when names are removed. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (R F : Finset E) {u f : ℝ} (K : Matrix V V ℝ)

theorem cut_delete_loss (up : 0 ≤ u) (fee : ∀ x, ((G.star F x).card : ℝ) ≤ f)
    (T : Finset V) :
    cut (actual G R u + K) T ≤ cut (actual G (R \ F) u + K) T + T.card * (f / u) := by
  have row (x : V) :
      ∑ y ∈ Tᶜ, (actual G R u + K) x y ≤
        (∑ y ∈ Tᶜ, (actual G (R \ F) u + K) x y) + f / u := by
    have h := actual_delete_loss G R F up fee x
    rw [← sum_add_sum_compl T, ← sum_add_sum_compl T (fun y => actual G (R \ F) u x y)] at h
    have inside : ∑ y ∈ T, actual G (R \ F) u x y ≤ ∑ y ∈ T, actual G R u x y :=
      sum_le_sum fun y _ => actual_mono G up sdiff_subset x y
    simp only [Matrix.add_apply, sum_add_distrib]
    linarith only [h,inside]
  rw [cut_sum, cut_sum]
  simpa only [sum_add_distrib, sum_const, nsmul_eq_mul] using
    sum_le_sum (s := T) (fun x _ => row x)

theorem cut_delete {n c : ℝ} (up : 0 ≤ u) (fn : 0 ≤ f)
    (fee : ∀ x, ((G.star F x).card : ℝ) ≤ f)
    (cost : n * (f / u) ≤ c / 2)
    (T : Finset V) (size : (T.card : ℝ) ≤ n) (bound : c ≤ cut (actual G R u + K) T) :
    c / 2 ≤ cut (actual G (R \ F) u + K) T := by
  have cap := (mul_le_mul_of_nonneg_right size (div_nonneg fn up)).trans cost
  linarith only [cap,bound,cut_delete_loss G R F K up fee T]

end
end MultiTotal.Walk
