import TotalColoring.SelectionLocalSource
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic

/-! The sum of products on k distinct indices is at most the
k-th power of the total divided by k factorial. A distinguished
index can be removed before applying this bound. -/

namespace TotalColoring.FlowChoice

open Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] (f : I → ℝ)

theorem erase_bound (hf : ∀ i, 0 ≤ f i) (i : I) (k : ℕ) :
    ∑ S ∈ (powersetCard (k + 1) (univ : Finset I)).filter (fun S => i ∈ S),
      ∏ j ∈ S, f j ≤ f i * ∑ S ∈ powersetCard k univ, ∏ j ∈ S, f j := by
  rw [mul_sum]
  apply sum_le_sum_of_injOn (fun S : Finset I => S.erase i)
  · intro S hs T ht eq
    change S.erase i = T.erase i at eq
    rw [← insert_erase (mem_filter.mp hs).2, ← insert_erase (mem_filter.mp ht).2, eq]
  · intro T ht
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ht
    obtain ⟨size, hit⟩ := mem_filter.mp hs
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_erase_of_mem hit, (mem_powersetCard.mp size).2, Nat.add_sub_cancel]⟩
  · intro S hs
    exact (mul_prod_erase S f (mem_filter.mp hs).2).symm.le
  · exact fun _ _ _ => mul_nonneg (hf i) (prod_nonneg fun j _ => hf j)

theorem product_bound (hf : ∀ i, 0 ≤ f i) {t : ℝ} (mass : ∑ i, f i ≤ t) (k : ℕ) :
    ∑ S ∈ powersetCard k univ, (∏ i ∈ S, f i) ≤ t ^ k / k.factorial := by
  have tn := (sum_nonneg (s := univ) (fun i _ => hf i)).trans mass
  induction k with
  | zero => simp
  | succ k ih =>
    let rows := powersetCard (k + 1) (univ : Finset I)
    have total := sum_le_sum (s := univ) fun i _ => erase_bound f hf i k
    simp only [sum_filter] at total
    rw [sum_comm, ← sum_mul] at total
    have count (S : Finset I) (hs : S ∈ rows) :
        (∑ i, if i ∈ S then (∏ j ∈ S, f j) else 0) =
          ((k : ℝ) + 1) * ∏ j ∈ S, f j := by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, (mem_powersetCard.mp hs).2,
        Nat.cast_add, Nat.cast_one]
    have step : ((k : ℝ) + 1) * (∑ S ∈ rows, ∏ j ∈ S, f j) ≤ t * (t ^ k / k.factorial) := by
      rw [mul_sum]
      refine le_trans (le_of_eq (sum_congr rfl fun S hs => (count S hs).symm)) ?_
      exact total.trans (mul_le_mul mass ih (sum_nonneg fun _ _ => prod_nonneg fun i _ => hf i) tn)
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k + 1 by positivity)
    refine step.trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp

end TotalColoring.FlowChoice
