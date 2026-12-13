import TotalColoring.KernelRoundCost

/-! Section 7. Round disjoint blocks using the cheaper of the two edits.
A new row contributes at most one unit, and a removed row can add at
most one unit through its column. -/

namespace TotalColoring.StoppedWalk.Kernel

open Finset
open scoped symmDiff

variable {V : Type} [Fintype V] [DecidableEq V] {F : Matrix V V ℝ} (h : Kernel F)

include h

theorem cut_change (U T : Finset V) : cut F T ≤ cut F U + (U ∆ T).card := by
  have sources : T ⊆ U ∪ (T \ U) := by
    intro x hx
    by_cases h : x ∈ U
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩)
  have targets : Tᶜ ⊆ Uᶜ ∪ (U \ T) := by
    intro x hx
    by_cases h : x ∈ U
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h, mem_compl.mp hx⟩)
    · exact mem_union_left _ (mem_compl.mpr h)
  have newRows : (∑ x ∈ T \ U, ∑ y ∈ Tᶜ, F x y) ≤ ((T \ U).card : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ T \ U, (1 : ℝ) := by
        apply sum_le_sum
        intro x _
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ Tᶜ)
          (fun y _ _ => h.nn x y)).trans (h.row x)
      _ = _ := by simp
  have newCols : (∑ x ∈ U, ∑ y ∈ U \ T, F x y) ≤ ((U \ T).card : ℝ) := by
    rw [sum_comm (f := fun x y => F x y)]
    calc
      _ ≤ ∑ _y ∈ U \ T, (1 : ℝ) := by
        apply sum_le_sum
        intro y _
        calc
          _ = ∑ x ∈ U, F y x := sum_congr rfl fun x _ => h.flip x y
          _ ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ U)
            (fun x _ _ => h.nn y x)).trans (h.row y)
      _ = _ := by simp
  have oldRows : (∑ x ∈ U, ∑ y ∈ Tᶜ, F x y) ≤ cut F U + (∑ x ∈ U, ∑ y ∈ U \ T, F x y) := by
    rw [cut_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [← sum_union (disjoint_compl_left.mono_right (sdiff_subset : U \ T ⊆ U))]
    exact sum_le_sum_of_subset_of_nonneg targets fun y _ _ => h.nn x y
  have disj : Disjoint (U \ T) (T \ U) := disjoint_sdiff.mono_left sdiff_subset
  rw [cut_sum F T, Finset.symmDiff_def, card_union_of_disjoint disj, Nat.cast_add]
  refine (sum_le_sum_of_subset_of_nonneg sources (fun x _ _ =>
    sum_nonneg fun y _ => h.nn x y)).trans ?_
  rw [sum_union disjoint_sdiff, ← add_assoc]
  exact add_le_add (oldRows.trans (add_le_add_right newCols _)) newRows

theorem round_blocks (U : Finset V) (blocks : Finset (Finset V))
    (sep : ∀ S ∈ blocks, ∀ T ∈ blocks, S ≠ T → Disjoint S T)
    (cost : ∀ S ∈ blocks,
      ((S ∩ U).card : ℝ) ≤ 2.5 * ∑ x ∈ S, cutRow F U x ∨
      ((S \ U).card : ℝ) ≤ 2.5 * ∑ x ∈ S, cutRow F U x) :
    ∃ T : Finset V, (∀ x, (∀ S ∈ blocks, x ∉ S) → (x ∈ T ↔ x ∈ U)) ∧
      (∀ S ∈ blocks, S ⊆ T ∨ Disjoint S T) ∧
      ((U ∆ T).card : ℝ) ≤ 2.5 * cut F U ∧ cut F T ≤ 3.5 * cut F U := by
  classical
  let erase (S : Finset V) := ((S ∩ U).card : ℝ) ≤ 2.5 * ∑ x ∈ S, cutRow F U x
  let edit (S : Finset V) := if erase S then S ∩ U else S \ U
  let D := blocks.biUnion edit
  have sub (S : Finset V) : edit S ⊆ S := by
    unfold edit
    split
    · exact inter_subset_left
    · exact sdiff_subset
  have here {S} (hs : S ∈ blocks) {x} (hx : x ∈ S) : x ∈ D ↔ x ∈ edit S := by
    refine ⟨?_, fun he => mem_biUnion.mpr ⟨S, hs, he⟩⟩
    intro hd
    obtain ⟨R, hr, he⟩ := mem_biUnion.mp hd
    have eq : R = S := by
      by_contra ne
      exact Finset.disjoint_left.mp (sep R hr S hs ne) (sub R he) hx
    exact eq ▸ he
  have bd : (D.card : ℝ) ≤ 2.5 * cut F U := by
    have disj : (↑blocks : Set (Finset V)).PairwiseDisjoint id :=
      fun S hs T ht ne => sep S hs T ht ne
    calc
      _ ≤ ((∑ S ∈ blocks, (edit S).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ S ∈ blocks, 2.5 * ∑ x ∈ S, cutRow F U x := by
        rw [Nat.cast_sum]
        apply sum_le_sum
        intro S hs
        unfold edit
        split
        · assumption
        · exact (cost S hs).resolve_left (by assumption)
      _ = 2.5 * ∑ x ∈ blocks.biUnion id, cutRow F U x := by
        rw [← mul_sum, sum_biUnion disj]
        rfl
      _ ≤ 2.5 * cut F U := by
        rw [← sum_cutRow]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (subset_univ _) fun x _ _ => h.cutRow_nonneg U x) (by norm_num)
  refine ⟨U ∆ D, ?_, ?_, by rwa [symmDiff_symmDiff_cancel_left], ?_⟩
  · intro x away
    have hd : x ∉ D := by
      intro hx
      obtain ⟨S, hs, he⟩ := mem_biUnion.mp hx
      exact away S hs (sub S he)
    simp [Finset.mem_symmDiff, hd]
  · intro S hs
    by_cases drop : erase S
    · right
      apply Finset.disjoint_left.mpr
      intro x hx
      simp [Finset.mem_symmDiff, here hs hx, edit, drop, hx]
    · left
      intro x hx
      by_cases inside : x ∈ U <;> simp [Finset.mem_symmDiff, here hs hx, edit, drop, hx, inside]
  · refine (h.cut_change U (U ∆ D)).trans ?_
    rw [symmDiff_symmDiff_cancel_left]
    linarith only [bd]

end TotalColoring.StoppedWalk.Kernel
