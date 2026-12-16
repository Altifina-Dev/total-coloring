import MultiStep.Match
import MultiStep.Pair
import MultiStep.Loss

/-! From the coverage and signed discrepancy estimates to a lower
bound for the matching rows. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R U : Finset E}
    {D : V → ℝ} {A B : Finset V} {d N γ η u t l : ℝ}

def hits (G : Graph V E) (U : Finset E) (A : Finset V) : ℝ :=
  ((A.filter fun x => (G.star U x).Nonempty).card : ℝ)

omit [DecidableEq V] in
theorem free_sum (G : Graph V E) (U : Finset E) (hm : G.Matching U) (A : Finset V) :
    ∑ x ∈ A, freeMass G U x = (A.card : ℝ) - hits G U A := by
  have eq (x : V) : freeMass G U x = 1 - if (G.star U x).Nonempty then 1 else 0 := by
    rw [freeMass_eq G U hm]
    split <;> norm_num
  simp only [eq, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, hits]

structure Occupied (G : Graph V E) (U : Finset E) (A B : Finset V) (η d : ℝ) : Prop where
  left : hits G U A ≤ 3 * η * d
  right : hits G U B ≤ 3 * η * d
  discrepancy : |hits G U A - hits G U B - ((A.card : ℝ) - B.card)| ≤ 2

omit [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype V] in
theorem hits_le {a h r : ℝ} (dp : 0 < d) (half : d ≤ 2*r) (big : 2 ≤ η*d)
    (small : a ≤ η) (bound : h ≤ 2 + a*d^2/r) : h ≤ 3 * η * d := by
  have rp : 0 < r := by linarith
  have e : a*d^2/r ≤ 2*η*d := by
    rw [div_le_iff₀ rp]
    nlinarith only [mul_le_mul_of_nonneg_right small (sq_nonneg d),
      mul_le_mul_of_nonneg_left half (show 0 ≤ η*d by linarith)]
  linarith

omit [DecidableEq V] in
theorem free_pair (sc : BoundaryScale d N γ η u) (p : PairData G R D A B d N γ η)
    (hm : G.Matching U) (o : Occupied G U A B η d) :
    0.49 * d / 2 ≤ max (∑ x ∈ A, freeMass G U x) (∑ x ∈ B, freeMass G U x) ∧
    |(∑ x ∈ A, freeMass G U x) - ∑ x ∈ B, freeMass G U x| ≤ 2 := by
  rw [free_sum G U hm, free_sum G U hm]
  constructor
  · have g := mul_le_mul_of_nonneg_right sc.tiny sc.dp.le
    rcases le_total (A.card : ℝ) B.card with h | h
    · apply le_max_of_le_right
      have l := p.size
      rw [width, max_eq_right h] at l
      linarith only [o.right, g, l, sc.dp]
    · apply le_max_of_le_left
      have l := p.size
      rw [width, max_eq_left h] at l
      linarith only [o.left, g, l, sc.dp]
  · have h := abs_le.mp o.discrepancy
    exact abs_le.mpr ⟨by linarith only [h.2], by linarith only [h.1]⟩

end
end MultiTotal.Walk
