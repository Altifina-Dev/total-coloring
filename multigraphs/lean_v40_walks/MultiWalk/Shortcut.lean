import TotalColoring.KernelRoundSets

/-!
## The shortcut contribution to a cut

For each paired core the cost of the cheaper edit is bounded by the cut
weight from its own vertices. Summing these bounds also controls the
vertices in the cut set on cores where it occupies at most half the core.
The families here may include empty pairs.
-/

namespace MultiTotal.Walk

open Finset TotalColoring.StoppedWalk
open scoped symmDiff

variable {V I : Type} [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}

private theorem shortcut_pair (h : Kernel Q) (U A B : Finset V) (ab : Disjoint A B)
    (size : 0.99 * max (A.card : ℝ) B.card ≤ min (A.card : ℝ) B.card)
    (lower : ∀ x ∈ A, ∀ y ∈ B, 0.99 ≤ max (A.card : ℝ) B.card * Q x y) :
    (((A ∪ B) ∩ U).card : ℝ) ≤ 2.5 * ∑ x ∈ A ∪ B, cutRow Q U x ∨
    (((A ∪ B) \ U).card : ℝ) ≤ 2.5 * ∑ x ∈ A ∪ B, cutRow Q U x := by
  rcases lt_or_ge 0 (max (A.card : ℝ) B.card) with pos | zero
  · have weak : 0.9 * max (A.card : ℝ) B.card ≤ min (A.card : ℝ) B.card :=
      (mul_le_mul_of_nonneg_right (by norm_num : (0.9 : ℝ) ≤ 0.99) pos.le).trans size
    refine h.round_pair U A B ab pos (weak.trans (min_le_left _ _))
      (weak.trans (min_le_right _ _)) ?_
    intro x hx y hy
    rw [div_le_iff₀ pos, mul_comm]
    exact lower x hx y hy
  · have ha : (A.card : ℝ) = 0 :=
      le_antisymm ((le_max_left _ _).trans zero) (Nat.cast_nonneg _)
    have hb : (B.card : ℝ) = 0 :=
      le_antisymm ((le_max_right _ _).trans zero) (Nat.cast_nonneg _)
    simp only [Nat.cast_eq_zero, card_eq_zero] at ha hb
    simp [ha, hb]

variable [Fintype I] (h : Kernel Q) (A B : I → Finset V)
    (ab : ∀ i, Disjoint (A i) (B i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (size : ∀ i, 0.99 * max ((A i).card : ℝ) (B i).card ≤ min ((A i).card : ℝ) (B i).card)
    (lower : ∀ i x, x ∈ A i → ∀ y, y ∈ B i →
      0.99 ≤ max ((A i).card : ℝ) (B i).card * Q x y)
    (U : Finset V)

include h ab dis size lower

theorem shortcut_strong :
    (∑ i, min (((A i ∪ B i) ∩ U).card : ℝ) (((A i ∪ B i) \ U).card : ℝ)) ≤
      2.5 * cut Q U := by
  have sep : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => A i ∪ B i) :=
    fun i _ j _ ne => dis i j ne
  calc
    _ ≤ ∑ i, 2.5 * ∑ x ∈ A i ∪ B i, cutRow Q U x := by
      apply sum_le_sum
      intro i _
      rcases shortcut_pair h U (A i) (B i) (ab i) (size i) (lower i) with inside | outside
      · exact (min_le_left _ _).trans inside
      · exact (min_le_right _ _).trans outside
    _ = 2.5 * ∑ x ∈ univ.biUnion (fun i => A i ∪ B i), cutRow Q U x := by
      rw [← mul_sum, sum_biUnion sep]
    _ ≤ _ := by
      rw [← sum_cutRow]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (subset_univ _) fun x _ _ => h.cutRow_nonneg U x) (by norm_num)

theorem shortcut :
    (∑ i, min (((A i ∪ B i) ∩ U).card : ℝ) (((A i ∪ B i) \ U).card : ℝ)) ≤
      9 * cut Q U := by
  refine (shortcut_strong h A B ab dis size lower U).trans
    (mul_le_mul_of_nonneg_right (by norm_num) ?_)
  rw [← sum_cutRow]
  exact sum_nonneg fun x _ => h.cutRow_nonneg U x

theorem shortcut_round :
    ∃ T : Finset V, (∀ x, (∀ i, x ∉ A i ∪ B i) → (x ∈ T ↔ x ∈ U)) ∧
      (∀ i, A i ∪ B i ⊆ T ∨ Disjoint (A i ∪ B i) T) ∧
      ((U ∆ T).card : ℝ) ≤ 2.5 * cut Q U ∧ cut Q T ≤ 3.5 * cut Q U := by
  let blocks := univ.image (fun i => A i ∪ B i)
  have sep : ∀ S ∈ blocks, ∀ T ∈ blocks, S ≠ T → Disjoint S T := by
    intro S hs T ht ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    obtain ⟨j, _, rfl⟩ := mem_image.mp ht
    exact dis i j (fun eq => ne (by rw [eq]))
  have cost : ∀ S ∈ blocks,
      ((S ∩ U).card : ℝ) ≤ 2.5 * ∑ x ∈ S, cutRow Q U x ∨
      ((S \ U).card : ℝ) ≤ 2.5 * ∑ x ∈ S, cutRow Q U x := by
    intro S hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    exact shortcut_pair h U (A i) (B i) (ab i) (size i) (lower i)
  obtain ⟨T, away, whole, changes, bound⟩ := h.round_blocks U blocks sep cost
  refine ⟨T, ?_, ?_, changes, bound⟩
  · intro x hx
    apply away
    intro S hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    exact hx i
  · exact fun i => whole _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩)

end MultiTotal.Walk
