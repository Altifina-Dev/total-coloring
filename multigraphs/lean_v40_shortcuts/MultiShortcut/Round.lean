import TotalColoring.KernelRoundSets

/-! Rounding a mixture of ordinary cores and pairs. Each core pays
for its changes using only cut rows with sources in that core. -/

namespace MultiTotal.Shortcut

open Finset TotalColoring.StoppedWalk
open scoped symmDiff

variable {V I : Type} [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}

private theorem cheaper {x y m c : ℝ} (pos : 0 < m) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (total : x + y = m) (cost : x * y * 0.99 ≤ m * c) :
    x ≤ 2.5 * c ∨ y ≤ 2.5 * c := by
  subst m
  rcases le_total x y with le | le
  · left
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [cost,mul_le_mul_of_nonneg_left le xn,mul_nonneg xn yn]
  · right
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [cost,mul_le_mul_of_nonneg_left le yn,mul_nonneg xn yn]

private theorem ordinary_cost (h : Kernel Q) (U A : Finset V)
    (lower : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 0.99 ≤ (A.card:ℝ) * Q x y) :
    ((A ∩ U).card : ℝ) ≤ 2.5 * ∑ x ∈ A, cutRow Q U x ∨
    ((A \ U).card : ℝ) ≤ 2.5 * ∑ x ∈ A, cutRow Q U x := by
  rcases A.eq_empty_or_nonempty with empty | nonempty
  · simp [empty]
  have pos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  refine cheaper pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ ?_
  · rw [add_comm,← Nat.cast_add,card_sdiff_add_card_inter]
  simp only [cutRow,sum_ite_mem]
  rw [mul_assoc,← nsmul_eq_mul,← sum_const,mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨xa,xu⟩ := mem_inter.mp hx
  have sub : A \ U ⊆ Uᶜ := fun _ hy => mem_compl.mpr (mem_sdiff.mp hy).2
  rw [← nsmul_eq_mul,← sum_const,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun y _ _ =>
    mul_nonneg pos.le (h.nn x y))
  refine sum_le_sum fun y hy => lower x xa y (mem_sdiff.mp hy).1 ?_
  exact fun eq => (mem_sdiff.mp hy).2 (eq ▸ xu)

private theorem core_cost (h : Kernel Q) (U A B : Finset V) (ab : Disjoint A B)
    (ordinary : B = ∅ → ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 0.99 ≤ (A.card:ℝ) * Q x y)
    (size : B.Nonempty → 0.9 * max (A.card:ℝ) B.card ≤ min (A.card:ℝ) B.card)
    (lower : ∀ x ∈ A, ∀ y ∈ B, 0.99 ≤ max (A.card:ℝ) B.card * Q x y) :
    (((A ∪ B) ∩ U).card : ℝ) ≤ 2.5 * ∑ x ∈ A ∪ B, cutRow Q U x ∨
    (((A ∪ B) \ U).card : ℝ) ≤ 2.5 * ∑ x ∈ A ∪ B, cutRow Q U x := by
  rcases B.eq_empty_or_nonempty with empty | nonempty
  · rw [empty,union_empty]
    exact ordinary_cost h U A (ordinary empty)
  have pos : 0 < max (A.card:ℝ) B.card :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr nonempty)) (le_max_right _ _)
  refine h.round_pair U A B ab pos ((size nonempty).trans (min_le_left _ _))
    ((size nonempty).trans (min_le_right _ _)) ?_
  intro x hx y hy
  rw [div_le_iff₀ pos,mul_comm]
  exact lower x hx y hy

variable [Fintype I] (h : Kernel Q) (A B : I → Finset V)
    (ab : ∀ i, Disjoint (A i) (B i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (ordinary : ∀ i, B i = ∅ → ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y →
      0.99 ≤ ((A i).card:ℝ) * Q x y)
    (size : ∀ i, (B i).Nonempty →
      0.9 * max ((A i).card:ℝ) (B i).card ≤ min ((A i).card:ℝ) (B i).card)
    (lower : ∀ i x, x ∈ A i → ∀ y, y ∈ B i →
      0.99 ≤ max ((A i).card:ℝ) (B i).card * Q x y)
    (U : Finset V)

include h ab dis ordinary size lower

theorem shortcut_strong :
    (∑ i, min (((A i ∪ B i) ∩ U).card : ℝ) (((A i ∪ B i) \ U).card : ℝ)) ≤
      2.5 * cut Q U := by
  have sep : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => A i ∪ B i) :=
    fun i _ j _ ne => dis i j ne
  calc
    _ ≤ ∑ i, 2.5 * ∑ x ∈ A i ∪ B i, cutRow Q U x := by
      refine sum_le_sum fun i _ => ?_
      rcases core_cost h U (A i) (B i) (ab i) (ordinary i) (size i) (lower i) with le | le
      · exact (min_le_left _ _).trans le
      · exact (min_le_right _ _).trans le
    _ = 2.5 * ∑ x ∈ univ.biUnion (fun i => A i ∪ B i), cutRow Q U x := by
      rw [← mul_sum,sum_biUnion sep]
    _ ≤ _ := by
      rw [← sum_cutRow]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (subset_univ _) fun x _ _ => h.cutRow_nonneg U x) (by norm_num)

theorem shortcut_round :
    ∃ T : Finset V, (∀ x, (∀ i, x ∉ A i ∪ B i) → (x ∈ T ↔ x ∈ U)) ∧
      (∀ i, A i ∪ B i ⊆ T ∨ Disjoint (A i ∪ B i) T) ∧
      ((U ∆ T).card : ℝ) ≤ 2.5 * cut Q U ∧ cut Q T ≤ 3.5 * cut Q U := by
  let blocks := univ.image (fun i => A i ∪ B i)
  have sep : ∀ S ∈ blocks, ∀ T ∈ blocks, S ≠ T → Disjoint S T := by
    intro S hs T ht ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact dis i j (fun eq => ne (by rw [eq]))
  have cost : ∀ S ∈ blocks,
      ((S ∩ U).card : ℝ) ≤ 2.5 * ∑ x ∈ S, cutRow Q U x ∨
      ((S \ U).card : ℝ) ≤ 2.5 * ∑ x ∈ S, cutRow Q U x := by
    intro S hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact core_cost h U (A i) (B i) (ab i) (ordinary i) (size i) (lower i)
  obtain ⟨T,away,whole,changes,bound⟩ := h.round_blocks U blocks sep cost
  refine ⟨T,?_,?_,changes,bound⟩
  · intro x hx
    apply away
    intro S hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact hx i
  · exact fun i => whole _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩)

end MultiTotal.Shortcut
