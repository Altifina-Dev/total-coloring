import TotalColoring.Coarea

/-! Section 7. Charge each core only for cut edges with source in that core.
The two possible changes are to remove its intersection with the set or
to add its complement. -/

namespace TotalColoring.StoppedWalk

open Finset
open scoped symmDiff

variable {V : Type} [Fintype V] [inst : DecidableEq V] {F : Matrix V V ℝ}

theorem cut_sum (F : Matrix V V ℝ) (U : Finset V) :
    cut F U = ∑ x ∈ U, ∑ y ∈ Uᶜ, F x y := by
  cases Subsingleton.elim inst (Classical.typeDecidableEq V)
  rfl

noncomputable def cutRow (F : Matrix V V ℝ) (U : Finset V) (x : V) :=
  if x ∈ U then ∑ y ∈ Uᶜ, F x y else 0

theorem sum_cutRow (F : Matrix V V ℝ) (U : Finset V) :
    ∑ x, cutRow F U x = cut F U := by
  simp only [cutRow, sum_ite_mem, univ_inter, cut_sum]

namespace Kernel

private theorem remove_cost {m x y u v w : ℝ} (pos : 0 < m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (a : 0.9 * m ≤ x + u) (b : 0.9 * m ≤ y + v) (cmp : x * y ≤ u * v)
    (cross : x * v * (0.99 / m) + y * u * (0.99 / m) ≤ w) :
    x + y ≤ 2.5 * w := by
  have prod : 2 * (x * y) ≤ x * v + y * u := by
    refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg hx hv) (mul_nonneg hy hu))
    nlinarith only [sq_nonneg (x * v - y * u), mul_le_mul_of_nonneg_left cmp (mul_nonneg hx hy)]
  have scale : 0.9 * m * (x + y) ≤ 2 * (x * v + y * u) := by
    nlinarith only [prod, mul_le_mul_of_nonneg_left a hy, mul_le_mul_of_nonneg_left b hx]
  rw [← add_mul, ← mul_div_assoc, div_le_iff₀ pos] at cross
  apply le_of_mul_le_mul_right _ pos
  nlinarith only [scale, cross, mul_nonneg pos.le (add_nonneg hx hy)]

variable (h : Kernel F)

include h

theorem cutRow_nonneg (U : Finset V) (x : V) : 0 ≤ cutRow F U x := by
  unfold cutRow
  split
  · exact sum_nonneg fun y _ => h.nn x y
  · exact le_rfl

private theorem cross_bound (U A B : Finset V) {t : ℝ}
    (entry : ∀ x ∈ A, ∀ y ∈ B, t ≤ F x y) :
    ((A ∩ U).card : ℝ) * (B \ U).card * t ≤ ∑ x ∈ A, cutRow F U x := by
  simp only [cutRow, sum_ite_mem]
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  have sub : B \ U ⊆ Uᶜ := fun _ hy => mem_compl.mpr (mem_sdiff.mp hy).2
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun y hy => entry x (mem_inter.mp hx).1 y (mem_sdiff.mp hy).1).trans
    (sum_le_sum_of_subset_of_nonneg sub fun y _ _ => h.nn x y)

/-- One of the two ways to round a pair costs at most 2.5 times its cut contribution. -/
theorem round_pair (U A B : Finset V) (disj : Disjoint A B) {m : ℝ} (pos : 0 < m)
    (a : 0.9 * m ≤ A.card) (b : 0.9 * m ≤ B.card)
    (entry : ∀ x ∈ A, ∀ y ∈ B, 0.99 / m ≤ F x y) :
    (((A ∪ B) ∩ U).card : ℝ) ≤ 2.5 * ∑ x ∈ A ∪ B, cutRow F U x ∨
    (((A ∪ B) \ U).card : ℝ) ≤ 2.5 * ∑ x ∈ A ∪ B, cutRow F U x := by
  have back (y) (hy : y ∈ B) (x) (hx : x ∈ A) : 0.99 / m ≤ F y x := by
    rw [h.flip]
    exact entry x hx y hy
  have cross := add_le_add (h.cross_bound U A B entry) (h.cross_bound U B A back)
  have size (S : Finset V) : (S.card : ℝ) = ((S ∩ U).card : ℝ) + (S \ U).card := by
    rw [add_comm, ← Nat.cast_add, card_sdiff_add_card_inter]
  rw [size A] at a
  rw [size B] at b
  rw [sum_union disj, union_inter_distrib_right, union_sdiff_distrib,
    card_union_of_disjoint (disj.mono inter_subset_left inter_subset_left),
    card_union_of_disjoint (disj.mono sdiff_subset sdiff_subset), Nat.cast_add, Nat.cast_add]
  rcases le_total (((A ∩ U).card : ℝ) * (B ∩ U).card)
      (((A \ U).card : ℝ) * (B \ U).card) with l | r
  · exact Or.inl (remove_cost pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) a b l cross)
  · rw [add_comm _ ((A \ U).card : ℝ)] at a
    rw [add_comm _ ((B \ U).card : ℝ)] at b
    refine Or.inr (remove_cost pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) a b r ?_)
    convert cross using 1
    ring

end Kernel
end TotalColoring.StoppedWalk
