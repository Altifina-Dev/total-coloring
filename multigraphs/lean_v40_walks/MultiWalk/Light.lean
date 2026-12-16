import MultiWalk.CoreMass
import MultiWalk.Shortcut

/-! A low-cut set has small one-step probability from each
nonexceptional start. The size of the family of large intersections
is controlled by the size of the same level set. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

theorem light {Q : Matrix V V ℝ} (h : Kernel Q) (W : Finset V)
    (A B : I → Finset V) (ab : ∀ i, Disjoint (A i) (B i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (size : ∀ i, 0.99 * max ((A i).card : ℝ) (B i).card ≤ min ((A i).card : ℝ) (B i).card)
    (lower : ∀ i x, x ∈ A i → ∀ y, y ∈ B i →
      0.99 ≤ max ((A i).card : ℝ) (B i).card * Q x y)
    (cover : ∀ y, y ∈ W ∨ ∃ i, y ∈ A i ∪ B i)
    {D N β k ε p : ℝ} (dp : 0 < D) (en : 0 ≤ ε) (tiny : 2.5 * β ≤ k)
    (large : ∀ i, 0.49 * D ≤ (A i ∪ B i).card)
    (cap : ∀ i j, Q i j ≤ p) (x : V)
    (plain : ∀ i, ∑ y ∈ A i ∪ B i, Q x y ≤ ε)
    (U : Finset V) (small : (U.card : ℝ) ≤ N * D)
    (few : ((U ∩ W).card : ℝ) < k * D) (low : cut Q U ≤ β * D) :
    ∑ y ∈ U, Q x y ≤ 2 * p * (k * D) + 6 * N * ε := by
  let C (i) := A i ∪ B i
  have pn := (h.nn x x).trans (cap x x)
  have a : ∑ y ∈ U ∩ W, Q x y ≤ p * (k * D) := by
    refine (sum_le_sum (s := U ∩ W) (fun y _ => cap x y)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left few.le pn
  have b : ((full C U).card : ℝ) * ε ≤ 6 * N * ε :=
    mul_le_mul_of_nonneg_right (full_card dp dis large small) en
  have c := shortcut_strong h A B ab dis size lower U
  have paid : p * (∑ i, min ((C i ∩ U).card : ℝ) ((C i \ U).card : ℝ)) ≤ p * (k * D) :=
    mul_le_mul_of_nonneg_left (c.trans (by
      linarith only [low, mul_le_mul_of_nonneg_right tiny dp.le])) pn
  refine (all_mass (Q x) (h.nn x) dis cover (U := U)).trans ?_
  have core := core_mass (C := C) (U := U) (Q x) (h.nn x) (cap x) pn plain
  refine (add_le_add a (core.trans (add_le_add b paid))).trans_eq ?_
  ring

end
end MultiTotal.Walk
