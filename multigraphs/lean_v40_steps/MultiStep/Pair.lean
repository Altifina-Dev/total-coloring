import MultiStep.Completion
import MultiStep.Boundary

/-! The numerical data for an active host. All boundary degrees count
names, including distinct parallel copies. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E]

def width (A B : Finset V) : ℝ := max (A.card : ℝ) B.card

structure SideData (G : Graph V E) (R : Finset E) (D : V → ℝ)
    (A : Finset V) (d N γ η : ℝ) : Prop where
  size : (A.card : ℝ) ≤ (N + 2) * d
  split : ∀ x ∈ A, |((G.star R x).card : ℝ) - γ / 4 * D x| ≤ 6
  point : ∀ x ∈ A, D x ≤ 0.0001 * d + 1
  total : (∑ x ∈ A, D x) ≤ η * d^2

structure PairData (G : Graph V E) (R : Finset E) (D : V → ℝ)
    (A B : Finset V) (d N γ η : ℝ) : Prop where
  left : SideData G R D A d N γ η
  right : SideData G R D B d N γ η
  size : 0.49 * d ≤ width A B
  small : |(A.card : ℝ) - B.card| ≤ η * d
  balance : (∑ x ∈ A, D x) - (∑ x ∈ B, D x) = d * ((A.card : ℝ) - B.card)

variable {G : Graph V E} {R : Finset E} {D : V → ℝ} {A B : Finset V}
    {d N γ η u : ℝ} (sc : BoundaryScale d N γ η u)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem sides_large (p : PairData G R D A B d N γ η) :
    width A B - η * d ≤ (A.card : ℝ) ∧ width A B - η * d ≤ (B.card : ℝ) := by
  obtain ⟨hl, hr⟩ := abs_le.mp p.small
  unfold width
  rcases le_total (A.card : ℝ) (B.card : ℝ) with h | h
  · rw [max_eq_right h]
    constructor <;> linarith
  · rw [max_eq_left h]
    constructor <;> linarith

omit [DecidableEq V] in
theorem remain_sum (G : Graph V E) (R : Finset E) (u : ℝ) (A : Finset V) :
    ∑ x ∈ A, remain (actual G R u) x =
      (A.card : ℝ) - ∑ x ∈ A, ((G.star R x).card : ℝ) / u := by
  simp only [remain, actual_row, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]

include sc

omit [DecidableEq V] in
theorem remain_side (p : SideData G R D A d N γ η) :
    (A.card : ℝ) - 2 * η * d ≤ ∑ x ∈ A, remain (actual G R u) x ∧
    ∑ x ∈ A, remain (actual G R u) x ≤ (A.card : ℝ) := by
  rw [remain_sum]
  exact ⟨sub_le_sub_left (sc.total A p.split p.size p.total) _,
    sub_le_self _ (sum_nonneg fun x _ => div_nonneg (Nat.cast_nonneg _) sc.up.le)⟩

omit [DecidableEq V] in
theorem remain_point (p : SideData G R D A d N γ η) {x : V} (hx : x ∈ A) :
    1 - 0.0002 ≤ remain (actual G R u) x ∧ remain (actual G R u) x ≤ 1 := by
  rw [remain, actual_row]
  exact ⟨sub_le_sub_left (sc.point (p.split x hx) (p.point x hx)) _,
    sub_le_self _ (div_nonneg (Nat.cast_nonneg _) sc.up.le)⟩

omit [DecidableEq V] in
theorem remain_width (p : PairData G R D A B d N γ η) :
    let w := max (∑ x ∈ A, remain (actual G R u) x) (∑ x ∈ B, remain (actual G R u) x)
    width A B / 3 ≤ w ∧ w ≤ width A B := by
  have a := remain_side sc p.left
  have b := remain_side sc p.right
  refine ⟨?_, max_le_max a.2 b.2⟩
  apply le_max_of_le_left
  apply le_trans _ a.1
  linarith only [(sides_large p).1, p.size, mul_le_mul_of_nonneg_right sc.tiny sc.dp.le, sc.dp]

omit [DecidableEq V] in
theorem remain_gap (p : PairData G R D A B d N γ η) :
    |(∑ x ∈ A, remain (actual G R u) x) - ∑ x ∈ B, remain (actual G R u) x| ≤
      61 * (N + 2) / γ := by
  have h := sc.gap A B p.left.split p.right.split p.left.size p.right.size p.balance p.small
  rw [remain_sum, remain_sum, ← abs_neg]
  convert h using 2
  ring

end
end MultiTotal.Walk
