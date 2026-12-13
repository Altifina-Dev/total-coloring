import TotalColoring.SlotsMatchingCost

/-!
# Simultaneous coverage by one matching

Minimize the sum of the discounted weights. The exchange inequality
gives a lower bound for the weighted average number of hits. Exponential
discounting bounds that average in terms of the least number of hits.
-/

namespace TotalColoring.PairPacking

open Finset
open scoped Classical

variable {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I]
    (F : I → Finset (V × V))

theorem optimum (E : Finset (V × V)) {s : ℕ} (hs : 0 < s) :
    ∃ M ⊆ E, Packing M ∧ M.card ≤ s ∧
      2 * s * cost F (weight F M) E ≤
        3 * ((Fintype.card V : ℝ)^2 + 4 * (Fintype.card V : ℝ) * s) * cost F (weight F M) M := by
  let choices := E.powerset.filter fun M => Packing M ∧ M.card ≤ s
  have someChoice : ∅ ∈ choices := by simp [choices, Packing]
  obtain ⟨M, hM, opt⟩ := choices.exists_min_image (fun M => ∑ i, weight F M i) ⟨_, someChoice⟩
  obtain ⟨h, pack, small⟩ := mem_filter.mp hM
  have sub := mem_powerset.mp h
  refine ⟨M, sub, pack, small, ?_⟩
  let w := weight F M
  have pos (i : I) := (weight_pos F M i).le
  obtain ⟨B, extra, one, room, low⟩ := cheap F w pos hs small
  have each (e : V × V) (he : e ∈ E) :
      2 * charge F w e ≤ 3 * (cost F w (blocked M e) + cost F w B) := by
    obtain ⟨subD, three, fresh, pack', sub', size'⟩ := exchange pack sub e he extra one room
    have step := opt _ (mem_filter.mpr ⟨mem_powerset.mpr sub', pack', size'⟩)
    exact (gain_le_cost F subD three fresh step).trans
      (mul_le_mul_of_nonneg_left (cost_union F w pos _ _) (by norm_num))
  have joint := sum_le_sum each
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at joint
  have card : (E.card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    exact_mod_cast (show E.card ≤ Fintype.card V ^ 2 by
      simpa only [Fintype.card_prod, pow_two] using card_le_univ E)
  have both := mul_le_mul card low
    (mul_nonneg (Nat.cast_nonneg _) (cost_nonneg F w pos B)) (sq_nonneg _)
  have all := mul_le_mul_of_nonneg_left (cost_blocked F w pos E M) (Nat.cast_nonneg (α := ℝ) s)
  change 2 * cost F w E ≤ _ at joint
  change 2 * s * cost F w E ≤ 3 * _ * cost F w M
  linarith only [mul_le_mul_of_nonneg_left joint (Nat.cast_nonneg (α := ℝ) s), both, all]

omit [Fintype V] in
theorem upper {M : Finset (V × V)} {s h : ℕ} (small : M.card ≤ s)
    (tail : (Fintype.card I : ℝ) * s * (9/10 : ℝ)^h ≤ 1) (i : I) :
    cost F (weight F M) M ≤
      (((M ∩ F i).card : ℝ) + h + 1) * ∑ j, weight F M j := by
  let w := weight F M
  let n (j : I) := (M ∩ F j).card
  have pos (j : I) : 0 < w j := weight_pos F M j
  have each (j : I) :
      w j * (n j : ℝ) ≤ ((n i : ℝ) + h) * w j + (9/10 : ℝ)^h * w i * s := by
    rcases le_total (n j) (n i + h) with lo | hi
    · have h' : (n j : ℝ) ≤ (n i : ℝ) + h := by exact_mod_cast lo
      rw [mul_comm (w j)]
      exact (mul_le_mul_of_nonneg_right h' (pos j).le).trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (by positivity) (pos i).le) (by positivity)))
    · have w' : w j ≤ (9/10 : ℝ)^h * w i := by
        change (9/10 : ℝ)^(n j) ≤ (9/10 : ℝ)^h * (9/10 : ℝ)^(n i)
        rw [mul_comm, ← pow_add]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
      have n' : (n j : ℝ) ≤ s := by exact_mod_cast (show n j ≤ s from (card_le_card inter_subset_left).trans small)
      exact (mul_le_mul w' n' (by positivity) ((pos j).le.trans w')).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (pos j).le))
  have joint := sum_le_sum (s := univ) (fun j _ => each j)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at joint
  have one : w i ≤ ∑ j, w j :=
    single_le_sum (f := w) (fun j _ => (pos j).le) (mem_univ i)
  rw [cost_eq]
  change ∑ j, w j * (n j : ℝ) ≤ ((n i : ℝ) + h + 1) * ∑ j, w j
  linarith only [joint, mul_le_mul_of_nonneg_right tail (pos i).le, one]

/-- The order and target sizes are the only data used for the coverage
estimate. No disjointness among the target sets is required. -/
theorem simultaneous {E : Finset (V × V)} (sub : ∀ i, F i ⊆ E)
    {s h : ℕ} (hs : 0 < s) {R : ℝ} (gap : (h : ℝ) + 1 < R / 2)
    (tail : (Fintype.card I : ℝ) * s * (9/10 : ℝ)^h ≤ 1) (posV : 0 < Fintype.card V)
    (large : ∀ i, 9 * R * ((Fintype.card V : ℝ)^2 + 4 * (Fintype.card V : ℝ) * s) ≤
      4 * (s : ℝ) * (F i).card) :
    ∃ M ⊆ E, Packing M ∧ M.card ≤ s ∧ ∀ i, R ≤ ((M ∩ F i).card : ℝ) := by
  obtain ⟨M, ok, pack, small, opt⟩ := optimum F E hs
  refine ⟨M, ok, pack, small, fun i => ?_⟩
  let B := (Fintype.card V : ℝ)^2 + 4 * (Fintype.card V : ℝ) * s
  let w := weight F M
  have posB : 0 < B := by unfold B; positivity
  have pos : 0 < ∑ j, w j := (weight_pos F M i).trans_le
    (single_le_sum (f := w) (fun j _ => (weight_pos F M j).le) (mem_univ i))
  have bound : 9 * R * B * ∑ j, w j ≤ 4 * (s : ℝ) * cost F w E := by
    rw [cost_eq, mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [inter_eq_right.mpr (sub j)]
    exact (mul_le_mul_of_nonneg_right (large j) (weight_pos F M j).le).trans_eq (by ring)
  have lower : 3 * R * ∑ j, w j ≤ 2 * cost F w M := by
    apply le_of_mul_le_mul_left _ posB
    change 2 * s * cost F w E ≤ 3 * B * cost F w M at opt
    linarith only [bound, opt]
  have high := upper F small tail i
  have comp : 3 * R ≤ 2 * (((M ∩ F i).card : ℝ) + h + 1) := by
    apply le_of_mul_le_mul_right _ pos
    change cost F w M ≤ _ * ∑ j, w j at high
    linarith only [high, lower]
  linarith only [gap, comp]

end TotalColoring.PairPacking
