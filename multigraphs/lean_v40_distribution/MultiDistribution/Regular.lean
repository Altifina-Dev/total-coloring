import MultiTotal.Counts
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-! Regular sets in Lemma 14.4. The boundary of a nonempty small
set is at least k by either the density gap or the multiplicity bound.
Deleting an ε fraction at each regular vertex removes at most an ε/g
fraction of this boundary. For larger sets the misses alone suffice. -/

namespace MultiTotal.Distribution

open Finset
open scoped Classical

variable {V E : Type} [Fintype E] [DecidableEq E] (G : Graph V E) (F : Finset E)

private theorem boundary_sum (S : Finset V) :
    (∑ x ∈ S, (G.star F x).card) =
      2 * (G.inside S ∩ F).card + (G.boundary S ∩ F).card := by
  have count (K : Finset E) : (K ∩ F).card = ∑ e ∈ F, if e ∈ K then 1 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm]
    simp
  rw [G.sum_inc, count, count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases ha : G.a e ∈ S <;> by_cases hb : G.b e ∈ S <;>
    simp [Graph.inside, Graph.boundary, ha, hb]

private theorem deleted_names {H : Finset E} (hs : H ⊆ F) (S : Finset V) :
    ((G.boundary S ∩ F).card : ℝ) ≤ ((G.boundary S ∩ H).card : ℝ) +
      ∑ x ∈ S, ((G.star (F \ H) x).card : ℝ) := by
  have split : (G.boundary S ∩ (F \ H)).card + (G.boundary S ∩ H).card =
      (G.boundary S ∩ F).card := by
    rw [← card_union_of_disjoint (sdiff_disjoint.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, sdiff_union_of_subset hs]
  have pay : (G.boundary S ∩ F).card ≤ (G.boundary S ∩ H).card +
      ∑ x ∈ S, (G.star (F \ H) x).card := by
    rw [boundary_sum]
    omega
  exact_mod_cast pay

private theorem from_boundary {k n t b : ℕ} (kp : 0 < k) (np : 1 ≤ n) (tp : 1 ≤ t)
    {r : ℝ} (rn : 0 ≤ r) (cut : t ≤ n → (1 - r) * k ≤ (b : ℝ)) :
    1 - r ≤ (1 - 1 / (n : ℝ)) / k * b + (t : ℝ) / n := by
  have np' : 0 < (n : ℝ) := Nat.cast_pos.mpr np
  have kp' : 0 < (k : ℝ) := by exact_mod_cast kp
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast np
  have w : 0 ≤ (1 - 1 / (n : ℝ)) / k :=
    div_nonneg (sub_nonneg.mpr ((div_le_one np').mpr n1)) kp'.le
  rcases le_total t n with small | large
  · have scaled := mul_le_mul_of_nonneg_left (cut small) w
    rw [mul_comm (1 - r), ← mul_assoc, div_mul_cancel₀ _ kp'.ne'] at scaled
    have low : 1 / (n : ℝ) ≤ (t : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast tp) np'.le
    linarith only [scaled, low, mul_nonneg (one_div_nonneg.mpr np'.le) rn]
  · have high : 1 ≤ (t : ℝ) / n := (one_le_div np').mpr (by exact_mod_cast large)
    exact (sub_le_self _ rn).trans (high.trans (le_add_of_nonneg_left
      (mul_nonneg w (Nat.cast_nonneg _))))

variable (M : Finset V) {k μ n : ℕ} {g : ℝ}
    (rate : (μ : ℝ) ≤ g * k) (reg : ∀ x ∈ M, (G.star F x).card = k)
    (mult : ∀ x ∈ M, ∀ y ∈ M, (G.bundle x y ∩ F).card ≤ μ)
    (gap : ∀ S ⊆ M, S.card ≤ n →
      2 * ((G.inside S ∩ F).card : ℝ) ≤ (1 - g) * k * S.card)

include reg in
private theorem regular_sum {S : Finset V} (sub : S ⊆ M) :
    2 * ((G.inside S ∩ F).card : ℝ) + ((G.boundary S ∩ F).card : ℝ) = k * (S.card : ℝ) := by
  have total : 2 * (G.inside S ∩ F).card + (G.boundary S ∩ F).card = k * S.card := by
    rw [← boundary_sum, sum_congr rfl (fun x hx => reg x (sub hx))]
    simp [mul_comm]
  exact_mod_cast total

include mult in
private theorem bundle_bound {S : Finset V} (sub : S ⊆ M) :
    2 * (G.inside S ∩ F).card ≤ S.card * ((S.card - 1) * μ) := by
  have local_bound (x : V) (hx : x ∈ S) :
      (G.star (G.inside S ∩ F) x).card ≤ (S.card - 1) * μ := by
    have cover : G.star (G.inside S ∩ F) x ⊆
        (S.erase x).biUnion fun y => G.bundle x y ∩ F := by
      intro e he
      obtain ⟨hit, inc⟩ := G.mem_star.mp he
      obtain ⟨both, original⟩ := mem_inter.mp hit
      obtain ⟨_, ha, hb⟩ := mem_filter.mp both
      rcases inc with rfl | rfl
      · exact mem_biUnion.mpr ⟨G.b e, mem_erase.mpr ⟨(G.ne e).symm, hb⟩,
          mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, G.ne e, Or.inl rfl, Or.inr rfl⟩, original⟩⟩
      · exact mem_biUnion.mpr ⟨G.a e, mem_erase.mpr ⟨G.ne e, ha⟩,
          mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (G.ne e).symm, Or.inr rfl, Or.inl rfl⟩, original⟩⟩
    refine ((card_le_card cover).trans card_biUnion_le).trans ?_
    exact (sum_le_sum (g := fun _ => μ) fun y hy =>
      mult x (sub hx) y (sub (mem_erase.mp hy).2)).trans_eq (by simp [card_erase_of_mem hx])
  have twice : (∑ x ∈ S, (G.star (G.inside S ∩ F) x).card) = 2 * (G.inside S ∩ F).card := by
    rw [G.sum_inc]
    calc
      _ = ∑ _e ∈ G.inside S ∩ F, 2 := by
        refine sum_congr rfl fun e he => ?_
        obtain ⟨_, a, b⟩ := mem_filter.mp (mem_inter.mp he).1
        simp [a, b]
      _ = _ := by simp [mul_comm]
  rw [← twice]
  exact (sum_le_sum local_bound).trans_eq (by simp)

include rate reg mult gap

theorem regular_cut {S : Finset V} (sub : S ⊆ M) (ne : S.Nonempty) (small : S.card ≤ n) :
    k ≤ (G.boundary S ∩ F).card := by
  have total := regular_sum G F M reg sub
  have tp : 1 ≤ S.card := card_pos.mpr ne
  have t1 : (1 : ℝ) ≤ S.card := by exact_mod_cast tp
  apply Nat.cast_le (α := ℝ) |>.mp
  rcases le_total 1 (g * S.card) with high | low
  · linarith only [total, gap S sub small, mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) k)]
  · have cap : (μ : ℝ) * S.card ≤ k := by
      linarith only [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α := ℝ) S.card),
        mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) k)]
    have bound : 2 * ((G.inside S ∩ F).card : ℝ) ≤
        (S.card : ℝ) * (((S.card - 1 : ℕ) : ℝ) * μ) := by
      exact_mod_cast bundle_bound G F M mult sub
    rw [Nat.cast_sub tp, Nat.cast_one] at bound
    linarith only [total, bound, mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr t1)]

theorem regular_cost (kp : 0 < k) (np : 1 ≤ n) {S : Finset V} (sub : S ⊆ M) (ne : S.Nonempty) :
    1 ≤ (1 - 1 / (n : ℝ)) / k * (G.boundary S ∩ F).card + (S.card : ℝ) / n := by
  have cut (small : S.card ≤ n) : (1 - (0 : ℝ)) * k ≤ (G.boundary S ∩ F).card := by
    rw [sub_zero, one_mul]
    exact Nat.cast_le.mpr (regular_cut G F M rate reg mult gap sub ne small)
  simpa only [sub_zero] using from_boundary kp np (card_pos.mpr ne) le_rfl cut

theorem regular_deleted (kp : 0 < k) (np : 1 ≤ n) (gp : 0 < g) {H : Finset E} {ε : ℝ}
    (hs : H ⊆ F) (en : 0 ≤ ε) (es : ε ≤ g / 2)
    (loss : ∀ x ∈ M, ((G.star (F \ H) x).card : ℝ) ≤ ε * k)
    {S : Finset V} (sub : S ⊆ M) (ne : S.Nonempty) :
    1 - 2 * ε / g ≤ (1 - 1 / (n : ℝ)) / k * (G.boundary S ∩ H).card + (S.card : ℝ) / n := by
  have cut (small : S.card ≤ n) : (1 - ε / g) * k ≤ (G.boundary S ∩ H).card := by
    have least : (k : ℝ) ≤ (G.boundary S ∩ F).card :=
      Nat.cast_le.mpr (regular_cut G F M rate reg mult gap sub ne small)
    have dense : g * k * S.card ≤ (G.boundary S ∩ F).card := by
      linarith only [regular_sum G F M reg sub, gap S sub small]
    have lost : (∑ x ∈ S, ((G.star (F \ H) x).card : ℝ)) ≤ ε * k * S.card := by
      refine (sum_le_sum (fun x hx => loss x (sub hx))).trans_eq ?_
      rw [sum_const, nsmul_eq_mul, mul_comm]
    have scale := mul_le_mul_of_nonneg_left dense (div_nonneg en gp.le)
    rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ gp.ne'] at scale
    have remain : 0 ≤ 1 - ε / g := sub_nonneg.mpr ((div_le_one gp).mpr (by linarith only [es, gp]))
    linarith only [scale, lost, deleted_names G F hs S, mul_le_mul_of_nonneg_left least remain]
  have nn := div_nonneg en gp.le
  have stronger := from_boundary kp np (card_pos.mpr ne) nn cut
  rw [mul_div_assoc]
  linarith only [stronger, nn]

end MultiTotal.Distribution
