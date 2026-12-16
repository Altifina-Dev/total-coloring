import TotalColoring.KernelRoundSets

/-! After rounding we bound the number of whole cores by the
size of the rounded set, before charging their occupied vertices. -/

namespace MultiTotal.Shortcut

open Finset
open scoped Classical
noncomputable section

def included {V I : Type} [DecidableEq V] [Fintype I] (C : I → Finset V) (T : Finset V) :=
  univ.filter fun i => C i ⊆ T

theorem occupied_bound {V I : Type} [DecidableEq V] [Fintype I]
    {W L T : Finset V} {C : I → Finset V} {D N η l : ℝ} (dp : 0 < D) (lp : 0 < l) (en : 0 ≤ η)
    (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (large : ∀ i, 8 * l * D ≤ (C i).card)
    (cover : ∀ x ∈ W, x ∈ L ∨ ∃ i, x ∈ C i)
    (occupied : ∀ i, ((C i ∩ W).card : ℝ) ≤ 2 * η * D)
    (whole : ∀ i, C i ⊆ T ∨ Disjoint (C i) T)
    (size : (T.card : ℝ) ≤ 8 * N * D) :
    ((included C T).card : ℝ) ≤ N/l ∧
      ((T ∩ W).card : ℝ) ≤ ((T ∩ L).card : ℝ) + 2 * η * (N/l) * D := by
  let J := univ.filter fun i => C i ⊆ T
  have sep : (J : Set I).PairwiseDisjoint C := fun i _ j _ ne => dis i j ne
  have sub : J.biUnion C ⊆ T := by
    intro x hx
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).2 h
  have total : (∑ i ∈ J, ((C i).card : ℝ)) ≤ 8 * N * D := by
    rw [← Nat.cast_sum, ← card_biUnion sep]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans size
  have few : (J.card : ℝ) ≤ N/l := by
    have low := sum_le_sum (s := J) (fun i _ => large i)
    rw [sum_const, nsmul_eq_mul] at low
    rw [le_div_iff₀ lp]
    apply le_of_mul_le_mul_right _ dp
    linarith only [low,total]
  refine ⟨few,?_⟩
  let Z := J.biUnion fun i => C i ∩ W
  have count : (Z.card : ℝ) ≤ 2 * η * (N/l) * D := by
    calc
      _ ≤ ∑ i ∈ J, ((C i ∩ W).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := J) (t := fun i => C i ∩ W))
      _ ≤ ∑ _i ∈ J, 2 * η * D := sum_le_sum fun i _ => occupied i
      _ = J.card * (2 * η * D) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ N/l * (2 * η * D) := mul_le_mul_of_nonneg_right few (by positivity)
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

end
end MultiTotal.Shortcut
