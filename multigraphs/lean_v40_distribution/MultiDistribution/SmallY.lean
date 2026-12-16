import MultiDistribution.FlipCut
import Mathlib.Algebra.BigOperators.Field

/-! Regular vertices outside the selected groups pay at least 0.18 each
in aggregate towards the normalized cut. The three covering sets need
not be disjoint for this lower bound. -/

namespace MultiTotal.Distribution

open Finset

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]

theorem small_y (G : Graph V E) (F : Finset E) (Y S U Z : Finset V) {k μ : ℕ}
    (kp : 0 < k) (cheap : cut G F S / k ≤ 1.02)
    (sub : Y ⊆ S) (cover : S ⊆ U ∪ Y ∪ Z)
    (degree : ∀ x ∈ Y, 0.995 ≤ ((G.star F x).card:ℝ)/k)
    (toU : ∀ x ∈ Y, links G F x U/k ≤ 0.8)
    (extra : (μ:ℝ)*Z.card/k ≤ 0.005)
    (mult : ∀ x ∈ Y, ∀ y ∈ Z, (G.bundle x y ∩ F).card ≤ μ)
    (induced : 2*inner G F Y/k ≤ 0.01 * Y.card) : Y.card ≤ 5 := by
  have kn : 0 ≤ (k:ℝ) := (Nat.cast_pos.mpr kp).le
  have add (x : V) (A B : Finset V) :
      links G F x (A ∪ B) ≤ links G F x A + links G F x B := by
    simp only [links_bundles]
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have pay (x : V) (hx : x ∈ Y) :
      0.19 ≤ (((G.star F x).card:ℝ) - links G F x S)/k + links G F x Y/k := by
    have total := div_le_div_of_nonneg_right ((links_mono G F x cover).trans
      ((add x (U ∪ Y) Z).trans (add_le_add (add x U Y) (links_mult G F x Z (mult x hx))))) kn
    rw [add_div,add_div] at total
    rw [sub_div]
    linarith only [degree x hx,toU x hx,extra,total]
  have low := sum_le_sum (s := Y) pay
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_div,← sum_div,links_inner] at low
  have part : (∑ x ∈ Y, (((G.star F x).card:ℝ) - links G F x S)) ≤ cut G F S := by
    rw [cut_eq,← sum_sub_distrib]
    exact sum_le_sum_of_subset_of_nonneg sub fun x _ _ => sub_nonneg.mpr (links_degree G F x S)
  by_contra! h
  have six : (6:ℝ) ≤ Y.card := by exact_mod_cast (show 6 ≤ Y.card by omega)
  linarith only [low,induced,cheap,div_le_div_of_nonneg_right part kn,six]

end MultiTotal.Distribution
