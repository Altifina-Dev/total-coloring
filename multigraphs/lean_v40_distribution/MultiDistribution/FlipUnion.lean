import MultiDistribution.FlipCut
import Mathlib.Algebra.BigOperators.Field

/-!
# Extending a normalized cut comparison to a disjoint set

The new vertices contribute their degrees. Their internal edge names
and their links to the old set must each be subtracted twice.
-/

namespace MultiTotal.Distribution

open Finset

variable {V E : Type} {d k : ℕ} {D L A B : ℝ}

private theorem sum_bound (Y : Finset V) (f g : V → ℝ) {a : ℝ}
    (point : ∀ x ∈ Y, |f x/k - g x/d| ≤ a) :
    |(∑ x ∈ Y, f x)/k - (∑ x ∈ Y, g x)/d| ≤ a*Y.card := by
  rw [sum_div,sum_div,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum point).trans_eq (by simp [mul_comm]))

theorem union_bound [Fintype E] [DecidableEq E] [DecidableEq V] (G : Graph V E)
    (F F' : Finset E) (U Y : Finset V) (dis : Disjoint U Y)
    (degrees : ∀ x ∈ Y, |((G.star F' x).card:ℝ)/k - ((G.star F x).card:ℝ)/d| ≤ D)
    (linksU : ∀ x ∈ Y, |links G F' x U/k - links G F x U/d| ≤ L)
    (induced : |inner G F' Y/k - inner G F Y/d| ≤ A*Y.card)
    (cell : |cut G F' U/k - cut G F U/d| ≤ B) :
    |cut G F' (U ∪ Y)/k - cut G F (U ∪ Y)/d| ≤ B + (D + 2*A + 2*L)*Y.card := by
  obtain ⟨dl,du⟩ := abs_le.mp (sum_bound Y (fun x => (G.star F' x).card)
    (fun x => (G.star F x).card) degrees)
  obtain ⟨ll,lu⟩ := abs_le.mp (sum_bound Y (fun x => links G F' x U)
    (fun x => links G F x U) linksU)
  obtain ⟨il,iu⟩ := abs_le.mp induced
  obtain ⟨cl,cu⟩ := abs_le.mp cell
  rw [cut_union G F' dis,cut_union G F dis]
  simp only [sub_div,add_div,mul_div_assoc,abs_le]
  constructor <;> linarith only [dl,du,ll,lu,il,iu,cl,cu]

end MultiTotal.Distribution
