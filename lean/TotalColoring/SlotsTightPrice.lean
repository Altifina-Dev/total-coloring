import TotalColoring.SlotsTightDense

/-!
# Squared prices of the slots in one part

The sum of squared prices is small even though the rare slots have
larger individual prices. For two adjacent groups, the same-color
events can therefore be charged by the inequality 2ab ≤ a² + b².
-/

namespace TotalColoring.Tight.Dense

open Finset
open scoped Classical

variable {X : Type*} [Fintype X] {R : X → X → Prop} {c r : ℕ} (h : Dense R c r)

theorem nonneg (R : X → X → Prop) (c r : ℕ) (s : X) : 0 ≤ price R c r s := by
  unfold price
  split <;> positivity

include h

theorem upper (s : X) : price R c r s ≤ 2 / (c : ℝ) := by
  have cp : (0 : ℝ) < c := by exact_mod_cast h.pos
  have rp : (0 : ℝ) < r := by exact_mod_cast h.pos.trans_le h.scale
  unfold price
  split
  · exact div_le_div_of_nonneg_right (by norm_num) cp.le
  · exact div_le_div_of_nonneg_left (by norm_num) cp (Nat.cast_le.mpr h.scale)

theorem squares (order : Fintype.card X ≤ 6 * r) :
    ∑ s, (price R c r s)^2 ≤ 25 / (r : ℝ) := by
  have cp : (0 : ℝ) < c := by exact_mod_cast h.pos
  have rp : (0 : ℝ) < r := by exact_mod_cast h.pos.trans_le h.scale
  have each (s : X) : (price R c r s)^2 ≤
      (2 / (r : ℝ))^2 + if s ∈ rare R r then (1 / (c : ℝ))^2 else 0 := by
    unfold price
    by_cases h : s ∈ rare R r
    · simp only [ite_eq_left h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · simp [h]
  have low : (Fintype.card X : ℝ) ≤ 6 * (r : ℝ) := by exact_mod_cast order
  have high : ((rare R r).card : ℝ) * r ≤ (c : ℝ)^2 := by
    exact_mod_cast h.rare_count.trans h.total
  have rareCost : ((rare R r).card : ℝ) * (1 / (c : ℝ))^2 ≤ 1 / (r : ℝ) := by
    field_simp
    linarith only [high]
  have usual : (Fintype.card X : ℝ) * (2 / (r : ℝ))^2 ≤ 24 / (r : ℝ) := by
    field_simp
    linarith only [low]
  apply (sum_le_sum (s := univ) (fun s _ => each s)).trans
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul]
  exact (add_le_add usual rareCost).trans_eq (by rw [← add_div]; norm_num)

end TotalColoring.Tight.Dense
