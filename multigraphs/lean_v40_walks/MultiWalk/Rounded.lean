import MultiWalk.Shortcut
import MultiWalk.Occupied

/-! Rounding changes few vertices, so a set with a small cut that
meets many targets still meets many live vertices after rounding. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open scoped symmDiff

omit [Fintype V] in
theorem card_le_change (X Y : Finset V) :
    (X.card : ℝ) ≤ Y.card + ((X ∆ Y).card : ℝ) := by
  have sub : X ⊆ Y ∪ (X ∆ Y) := by
    intro x hx
    by_cases h : x ∈ Y
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_symmDiff.mpr (.inl ⟨hx,h⟩))
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

omit [Fintype V] in
theorem inter_drop (U T W : Finset V) :
    ((U ∩ W).card : ℝ) ≤ ((T ∩ W).card : ℝ) + ((U ∆ T).card : ℝ) := by
  have sub : (U ∩ W) ∆ (T ∩ W) ⊆ U ∆ T := by
    intro x hx
    simp only [mem_symmDiff,mem_inter] at *
    tauto
  exact (card_le_change _ _).trans (add_le_add le_rfl (Nat.cast_le.mpr (card_le_card sub)))

theorem rounded {Q : Matrix V V ℝ} (h : Kernel Q) (W L : Finset V)
    (A B : I → Finset V) (ab : ∀ i, Disjoint (A i) (B i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (size : ∀ i, 0.99 * max ((A i).card : ℝ) (B i).card ≤ min ((A i).card : ℝ) (B i).card)
    (lower : ∀ i x, x ∈ A i → ∀ y, y ∈ B i →
      0.99 ≤ max ((A i).card : ℝ) (B i).card * Q x y)
    (cover : ∀ y ∈ W, y ∈ L ∨ ∃ i, y ∈ A i ∪ B i)
    {D N β k η : ℝ} (dp : 0 < D) (en : 0 ≤ η) (tiny : 2.5 * β ≤ 0.9 * N)
    (budget : 24 * N * η + 2.5 * β ≤ k / 2)
    (large : ∀ i, 0.49 * D ≤ (A i ∪ B i).card)
    (occupied : ∀ i, (((A i ∪ B i) ∩ W).card : ℝ) ≤ 6 * η * D)
    (U : Finset V) (small : (U.card : ℝ) ≤ N * D)
    (many : k * D ≤ ((U ∩ W).card : ℝ)) (low : cut Q U < β * D) :
    ∃ T : Finset V, (T.card : ℝ) ≤ 1.9 * N * D ∧
      (∀ i, A i ∪ B i ⊆ T ∨ Disjoint (A i ∪ B i) T) ∧
      k / 2 * D ≤ ((T ∩ L).card : ℝ) ∧ cut Q T < 3.5 * β * D := by
  obtain ⟨T,_,whole,edit,cost⟩ := shortcut_round h A B ab dis size lower U
  have ts : (T.card : ℝ) ≤ 1.9 * N * D := by
    have le := card_le_change T U
    rw [symmDiff_comm T U] at le
    linarith only [le,edit,small,low,mul_le_mul_of_nonneg_right tiny dp.le]
  have paid := occupied_bound dp en dis large cover occupied whole ts
  refine ⟨T,ts,whole,?_,by linarith only [cost,low]⟩
  linarith only [many, inter_drop U T W, paid, edit, low,
    mul_le_mul_of_nonneg_right budget dp.le]

end
end MultiTotal.Walk
