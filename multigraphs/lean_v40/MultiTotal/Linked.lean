import MultiTotal.LinkedWeights
import Mathlib.Data.Fintype.BigOperators

/-!
# Sums over linked objects

Lemma 2.8 of v40. For the individual pattern bound the nonnegativity
of a nonroot row bound follows from the hypotheses whenever there is
an object. The overall bound holds even if the object set is empty.
-/

namespace MultiTotal.Linked.Data

open Finset
open scoped Classical
noncomputable section

variable {Q α : Type} [Fintype Q] {j : ℕ} (D : Data Q j)

def terms : Finset (Pos j → Q) := univ.filter D.valid

def pattern (C : Pos j → α) := D.terms.filter (Matches C)

private theorem cost_nn (hd : ∀ i ∉ D.roots, 0 ≤ D.d i) (i : Pos j) : 0 ≤ D.cost i := by
  unfold cost
  split
  · exact D.m_nn (by assumption)
  · exact hd i (by assumption)

private theorem pattern_cost (C : Pos j → α) (hd : ∀ i ∉ D.roots, 0 ≤ D.d i) :
    (∑ x ∈ D.pattern C, D.weight x) ≤ ∏ i ∈ firsts C, D.cost i := by
  let a := fun i => if i ∈ firsts C then D.cost i else 1
  have nn (i) : 0 ≤ a i := by
    unfold a
    split
    · exact D.cost_nn hd i
    · exact zero_le_one
  have b := rows (D.row C) a (D.row_nn C) nn (D.row_past C) (D.row_sum C)
  unfold a at b
  rw [Fintype.prod_ite_mem] at b
  refine le_trans ?_ b
  calc
    _ = ∑ x ∈ D.pattern C, ∏ i, D.row C i x (x i) := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨ht, hm⟩ := mem_filter.mp hx
      exact (D.row_product C (mem_filter.mp ht).2 hm).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => prod_nonneg fun i _ => D.row_nn C i x _)

/-- The pattern can be any partition, represented by the fibers of C.
Only the first occurrence of each class incurs a row bound. -/
theorem linked_pattern_of_nonneg (C : Pos j → α) (hd : ∀ i ∉ D.roots, 0 ≤ D.d i) :
    (∑ x ∈ D.pattern C, D.weight x) ≤
      (∏ i ∈ firsts C ∩ D.roots, D.m i) * ∏ i ∈ firsts C \ D.roots, D.d i := by
  rw [← prod_piecewise]
  exact D.pattern_cost C hd

theorem linked_pattern [Nonempty Q] (C : Pos j → α) :
    (∑ x ∈ D.pattern C, D.weight x) ≤
      (∏ i ∈ firsts C ∩ D.roots, D.m i) * ∏ i ∈ firsts C \ D.roots, D.d i :=
  D.linked_pattern_of_nonneg C (fun _ hi => D.d_nn hi)

def allowance : ℝ :=
  D.m 0 * (∏ i ∈ D.roots.erase 0, max 1 (D.m i)) *
    ∏ i ∈ univ \ D.roots, max 1 (D.d i)

theorem allowance_nn : 0 ≤ D.allowance :=
  mul_nonneg (mul_nonneg (D.m_nn D.start) (prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)))
    (prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _))

/-- The factor at position zero is never replaced by one. -/
private theorem common [Nonempty Q] (C : Pos j → α) :
    (∑ x ∈ D.pattern C, D.weight x) ≤ D.allowance := by
  have hd : ∀ i ∉ D.roots, 0 ≤ D.d i := fun _ hi => D.d_nn hi
  refine (D.pattern_cost C hd).trans ?_
  rw [← mul_prod_erase _ _ (first_zero C), show D.cost 0 = D.m 0 from ite_eq_left D.start]
  have sub : (firsts C).erase 0 ⊆ univ.erase 0 :=
    fun _ h => mem_erase.mpr ⟨(mem_erase.mp h).1, mem_univ _⟩
  let b := fun i => max 1 (D.cost i)
  have extend : (∏ i ∈ (firsts C).erase 0, D.cost i) ≤ ∏ i ∈ univ.erase 0, b i := by
    refine le_trans (prod_le_prod₀ (g := b) (fun i _ => D.cost_nn hd i)
      (fun i _ => le_max_right 1 _)) ?_
    exact prod_le_prod_of_subset_of_one_le₀ sub
      (fun _ _ => zero_le_one.trans (le_max_left _ _)) (fun _ _ _ => le_max_left _ _)
  have left : (univ.erase 0) ∩ D.roots = D.roots.erase 0 := by
    ext i
    simp
  have right : (univ.erase 0) \ D.roots = univ \ D.roots := by
    ext i
    by_cases h : i = 0 <;> simp [h, D.start]
  unfold allowance
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (D.m_nn D.start)
  refine extend.trans_eq ?_
  rw [← prod_inter_mul_prod_sdiff (univ.erase 0) D.roots b, left, right]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [b, cost, mem_of_mem_erase hi]
  · exact prod_congr rfl fun i hi => by simp [b, cost, (mem_sdiff.mp hi).2]

/-- Every sequence has a unique function recording the first position of
each class. Summing over all such functions costs at most (j+1)^(j+1). -/
theorem linked_sum :
    (∑ x ∈ D.terms, D.weight x) ≤ ((j : ℝ) + 1) ^ (j + 1) *
      D.m 0 * (∏ i ∈ D.roots.erase 0, max 1 (D.m i)) *
        ∏ i ∈ univ \ D.roots, max 1 (D.d i) := by
  rw [mul_assoc, mul_assoc, ← mul_assoc (D.m 0)]
  change _ ≤ ((j : ℝ) + 1) ^ (j + 1) * D.allowance
  by_cases ne : Nonempty Q
  case neg =>
    rw [sum_eq_zero (fun x _ => (ne ⟨x 0⟩).elim)]
    exact mul_nonneg (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _) D.allowance_nn
  rw [← sum_fiberwise_of_maps_to (g := fun x => leader x) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _c : Pos j → Pos j, D.allowance := by
      refine sum_le_sum fun c _ => le_trans ?_ (D.common c)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => D.weight_nn _)
      intro x hx
      obtain ⟨ht, eq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨ht, matches_leader eq⟩
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin]
      simp

end
end MultiTotal.Linked.Data
