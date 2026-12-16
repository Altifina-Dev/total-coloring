import MultiPath.Labels
import TotalColoring.Routes

/-!
## Losing a set of actual reserve names

An arbitrary set of names D gives a symmetric test on vertex pairs.
The row bound uses the degree of D in the original multigraph, even
when several of its edges have the same endpoints.
-/

namespace MultiTotal.Walk

open Finset TotalColoring.StoppedWalk TotalColoring.Oriented
open scoped Classical

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {S : Finset V} {m : ℕ} {T τ : ℝ} (X : System C S m T τ) (j : C)
    (G : Graph V E) (R F : Finset E) (u : ℝ) (D : Finset E)

theorem forbid_row {d : ℝ} (hd : 0 ≤ d) (fee : ∀ x, ((G.star D x).card : ℝ) ≤ d) (x : V) :
    (∑ y, ∑ r : Route V m,
      if ∃ k, ∃ e ∈ D, pick G R F u (X.K j) (r.2 k).1 (r.2 k).2 = some e
      then X.weights j x y r else 0) ≤ ((m : ℝ) + 1) * d * X.p := by
  let bad (v w : V) := ∃ e ∈ D, pick G R F u (X.K j) v w = some e
  have bound := (X.kernels j).forbidden_use (n := m) (T := T) (X.expand j)
    bad hd (pick_few G R F u (X.K j) D fee) x
  refine le_trans (le_of_eq ?_) bound
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem forbid_flip (r : Route V m) :
    (∃ k, ∃ e ∈ D, pick G R F u (X.K j) (r.2 k).1 (r.2 k).2 = some e) ↔
      ∃ k, ∃ e ∈ D, pick G R F u (X.K j) (r.2 k).2 (r.2 k).1 = some e := by
  refine exists_congr fun k => ?_
  rw [pick_symm G R F u (X.K j) (r.2 k).1 (r.2 k).2]

end MultiTotal.Walk
