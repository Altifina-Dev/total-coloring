import TotalColoring.RoundResidual

/-! The miss count at a vertex is the number of requests it must
make. Double counting identifies the budget on each tested set. -/

namespace TotalColoring.Round

open Finset Split
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ}

def requests (J : Fin r → SimpleGraph V) (x : V) :=
  (univ.filter fun i => free (J i) x).card

theorem requests_eq (J : Fin r → SimpleGraph V) (S : Finset V) :
    (∑ x ∈ S, (requests J x : ℝ)) = ∑ i, losses (J i) S := by
  simp only [requests, losses, ← sum_boole]
  exact sum_comm

variable [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {J : Fin r → SimpleGraph V}
    {d N j t : ℕ} {L : ℝ}

theorem Picked.requests_near (h : Picked G T d N j t r L J) {S : Finset V} (hs : S ∈ T) :
    |(∑ x ∈ S, (requests J x : ℝ)) - r * (S.card / (N : ℝ))| ≤ 17 * err d := by
  rw [requests_eq]
  exact h.2.2.1 S hs

theorem Picked.requests_degree [DecidableEq V] [DecidableRel G.Adj]
    (h : Picked G T d N j t r L J) (reg : G.IsRegularOfDegree t)
    (le : r ≤ t) (x : V) :
    (G \ selected J).degree x = t - r + requests J x := by
  have eq := h.remaining reg x
  rw [← requests_eq, sum_singleton] at eq
  have z : (G \ selected J).degree x + r = t + requests J x := by exact_mod_cast eq
  omega

end
end TotalColoring.Round
