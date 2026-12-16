import TotalColoring.KernelRoundSets

/-! The rounded set contains at most four times N whole cores. Each of
them contributes at most six times ηD occupied targets. -/

namespace MultiTotal.Walk

open Finset

theorem occupied_bound {V I : Type} [DecidableEq V] [Fintype I]
    {W L T : Finset V} {C : I → Finset V} {D N η : ℝ} (dp : 0 < D) (en : 0 ≤ η)
    (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (large : ∀ i, 0.49 * D ≤ (C i).card)
    (cover : ∀ x ∈ W, x ∈ L ∨ ∃ i, x ∈ C i)
    (occupied : ∀ i, ((C i ∩ W).card : ℝ) ≤ 6 * η * D)
    (whole : ∀ i, C i ⊆ T ∨ Disjoint (C i) T)
    (size : (T.card : ℝ) ≤ 1.9 * N * D) :
    ((T ∩ W).card : ℝ) ≤ ((T ∩ L).card : ℝ) + 24 * N * η * D := by
  let J := univ.filter fun i => C i ⊆ T
  have sep : (J : Set I).PairwiseDisjoint C := fun i _ j _ ne => dis i j ne
  have sub : J.biUnion C ⊆ T := by
    intro x hx
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).2 h
  have total : (∑ i ∈ J, ((C i).card : ℝ)) ≤ 1.9 * N * D := by
    rw [← Nat.cast_sum, ← card_biUnion sep]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans size
  have few : (J.card : ℝ) ≤ 4 * N := by
    have low := sum_le_sum (s := J) (fun i _ => large i)
    rw [sum_const, nsmul_eq_mul] at low
    apply le_of_mul_le_mul_right _ dp
    linarith only [low, total, mul_nonneg (Nat.cast_nonneg (α := ℝ) J.card) dp.le]
  let Z := J.biUnion fun i => C i ∩ W
  have count : (Z.card : ℝ) ≤ 24 * N * η * D := by
    calc
      _ ≤ ∑ i ∈ J, ((C i ∩ W).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := J) (t := fun i => C i ∩ W))
      _ ≤ ∑ _i ∈ J, 6 * η * D := sum_le_sum fun i _ => occupied i
      _ = J.card * (6 * η * D) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 4 * N * (6 * η * D) := mul_le_mul_of_nonneg_right few (by positivity)
      _ = _ := by ring
  have targets : T ∩ W ⊆ (T ∩ L) ∪ Z := by
    intro x hx
    obtain ⟨ht, hw⟩ := mem_inter.mp hx
    rcases cover x hw with hl | ⟨i, hi⟩
    · exact mem_union_left _ (mem_inter.mpr ⟨ht, hl⟩)
    have inside := (whole i).resolve_right (fun h => disjoint_left.mp h hi ht)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, inside⟩, mem_inter.mpr ⟨hi, hw⟩⟩)
  refine le_trans ?_ (add_le_add le_rfl count)
  exact_mod_cast (card_le_card targets).trans (card_union_le _ _)

end MultiTotal.Walk
