import MultiMain.ImbalanceTests
import MultiMain.ImbalanceScale

/-!
## The side-difference bound (st:ds)

Use the miss tests on the two sides of the same padding graph and the
incoming and outgoing tests on its nonvirtual names. The prescribed
difference of side orders is at most β d + 2.
-/

namespace MultiTotal.Stage

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {R D : Finset E} {Q : V → Finset E} {m : V → ℕ} {d N q : ℕ} {β γ : ℝ}

theorem Erasure.st_ds (a : Erasure G R D m d Q)
    (L Z : Finset V) (B : Finset E) (cross : Opposite G D B L Z)
    (dp : 0 < d) (np : 2 ≤ N) (qd : q ≤ d)
    (bn : 0 ≤ β) (gp : 0 < γ) (gl : γ ≤ 1) (order : Z.card ≤ L.card)
    (offset : (L.card : ℝ) - Z.card ≤ β * d + 2)
    (left : |(∑ x ∈ L, (m x : ℝ)) - q * (L.card : ℝ) / ((N * d : ℕ) : ℝ)| ≤ 17 * err d)
    (right : |(∑ x ∈ Z, (m x : ℝ)) - q * (Z.card : ℝ) / ((N * d : ℕ) : ℝ)| ≤ 17 * err d)
    (out : (tally Q (leave B (L ∪ Z)) : ℝ) ≤ boundaryMean d N q β γ + err d)
    (inc : (tally Q (enter G B (L ∪ Z)) : ℝ) ≤ boundaryMean d N q β γ + err d) :
    |(deficits G Q L : ℝ) - deficits G Q Z| ≤ sideError d N q β γ :=
  side_estimate dp np qd bn gp gl order offset (a.imbalance L Z B cross) left right out inc

theorem Picked.st_ds {A : Finset E} {T : Finset (Finset V)} {j t : ℕ}
    {M : Fin q → Finset E} (pick : Picked G A T d N j t q γ M)
    (a : Erasure G R D (Round.missed G M) d Q)
    (L Z : Finset V) (B : Finset E) (cross : Opposite G D B L Z)
    (dp : 0 < d) (np : 2 ≤ N) (qd : q ≤ d)
    (bn : 0 ≤ β) (gp : 0 < γ) (gl : γ ≤ 1) (order : Z.card ≤ L.card)
    (offset : (L.card : ℝ) - Z.card ≤ β * d + 2) (left : L ∈ T) (right : Z ∈ T)
    (out : (tally Q (leave B (L ∪ Z)) : ℝ) ≤ boundaryMean d N q β γ + err d)
    (inc : (tally Q (enter G B (L ∪ Z)) : ℝ) ≤ boundaryMean d N q β γ + err d) :
    |(deficits G Q L : ℝ) - deficits G Q Z| ≤ sideError d N q β γ :=
  a.st_ds L Z B cross dp np qd bn gp gl order offset (pick.misses L left) (pick.misses Z right)
    out inc

end
end MultiTotal.Stage
