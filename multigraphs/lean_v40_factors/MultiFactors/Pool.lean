import MultiFactors.Relative
import MultiDistribution.Layer

/-! Pool the expectations of the factors before estimating the error.
Their names partition the trimmed graph, so only the discrepancy of
the original trim and the factor 1 - 1/n enter the estimate. -/

namespace MultiTotal.Division

open Finset Distribution
open scoped Classical
noncomputable section

variable {V E I J : Type} {G : Graph V E} {p : ℕ}

def Plan.signedLoad [Fintype V] (P : Plan G J p) (L : Layer G J) (j : J) : ℝ :=
  ∑ x, if x ∉ P.W ∧ P.cell x = some j then
    (if P.side x then (1:ℝ) else -1) * L.load x else 0

section

variable [Fintype I] [DecidableEq E] {r : ℝ}

theorem pool_weights (W : I → Layer G J)
    (disj : Pairwise fun i j => Disjoint (W i).F (W j).F)
    (same : ∀ i, (W i).r = r) (T : Finset E) :
    (∑ i, ∑ e ∈ T, (W i).weight e) = r * (T ∩ univ.biUnion (fun i => (W i).F)).card := by
  have pair : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => T ∩ (W i).F) :=
    fun _ _ _ _ ne => (disj ne).mono inter_subset_right inter_subset_right
  simp only [Layer.sum_weight,same]
  rw [← mul_sum,inter_biUnion,card_biUnion pair,Nat.cast_sum]

theorem pool_load (W : I → Layer G J)
    (disj : Pairwise fun i j => Disjoint (W i).F (W j).F)
    (same : ∀ i, (W i).r = r) (x : V) :
    (∑ i, (W i).load x) = r * (G.star (univ.biUnion fun i => (W i).F) x).card := by
  have pair : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => G.star (W i).F x) :=
    fun _ _ _ _ ne => (disj ne).mono (filter_subset _ _) (filter_subset _ _)
  have join : G.star (univ.biUnion fun i => (W i).F) x =
      univ.biUnion (fun i => G.star (W i).F x) := filter_biUnion _ _ _
  simp only [Layer.load,same]
  rw [← mul_sum,join,card_biUnion pair,Nat.cast_sum]

theorem Plan.pool_signed [Fintype V] (P : Plan G J p) (W : I → Layer G J)
    (disj : Pairwise fun i j => Disjoint (W i).F (W j).F)
    (same : ∀ i, (W i).r = r) (j : J) :
    (∑ i, P.signedLoad (W i) j) = r * P.signed (univ.biUnion fun i => (W i).F) j := by
  unfold signedLoad signed
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hit : x ∉ P.W ∧ P.cell x = some j
  · simp only [ite_eq_left hit,← mul_sum,pool_load W disj same]
    rw [mul_left_comm]
  · simp [hit]

end

theorem pool_error {q k d n : ℕ} {a t r err : ℝ}
    (kp : 0 < k) (dp : 0 < d) (np : 0 < n) (en : 0 ≤ err)
    (rate : r = (1-1/(n:ℝ))/k)
    (trim : |t - ((q*k:ℕ):ℝ)/d*a| ≤ err) :
    |r*t - (q:ℝ)/d*a| ≤ err/k + (q:ℝ)*|a|/(n*d) := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast np
  have rn : 0 ≤ r := by
    rw [rate]
    exact div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one one |>.trans
      (by norm_num))) (Nat.cast_nonneg _)
  have cap : r ≤ 1/(k:ℝ) := by
    rw [rate]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (Nat.cast_nonneg _)
  have split : r*t - (q:ℝ)/d*a = r*(t - ((q*k:ℕ):ℝ)/d*a) - (q:ℝ)*a/(n*d) := by
    rw [rate,Nat.cast_mul]
    field_simp
    ring
  rw [split]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg rn]
    exact (mul_le_mul_of_nonneg_left trim rn).trans
      ((mul_le_mul_of_nonneg_right cap en).trans_eq (by ring))
  · apply le_of_eq
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg q),
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*d)]

end
end MultiTotal.Division
