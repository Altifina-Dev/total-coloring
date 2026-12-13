import TotalColoring.DivideSumBlocks

/-! A nonempty dyadic block bounds the row budget by its inverse
lower threshold. Splitting each test by palette colour does not
increase the number of blocks seen at a fixed element and scale. -/

namespace TotalColoring.Divide

open Finset
open scoped Classical
noncomputable section

variable {I X C : Type} [Fintype I] [Fintype X] (a : I → X → ℝ) {A : ℝ}

theorem contact_incidence (hA : 0 < A) (nn : ∀ i x, 0 ≤ a i x)
    (rows : ∀ x, ∑ i, a i x ≤ A) (cap : ∀ i x, a i x ≤ 1 / A) (x : X) (j : ℕ) :
    ((univ.filter fun i => x ∈ block (a i) j).card : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * j) := by
  let U := univ.filter fun i => x ∈ block (a i) j
  let d := (2 : ℝ) ^ j * 2
  have pos : 0 < d := by unfold d; positivity
  have low (i : I) (hi : i ∈ U) : 1 ≤ a i x * d := by
    have h := (mem_block.mp (mem_filter.mp hi).2).1
    rw [div_pow, one_pow, div_div] at h
    exact ((div_lt_iff₀ pos).mp h).le
  change (U.card : ℝ) ≤ _
  rcases U.eq_empty_or_nonempty with empty | ⟨i, hi⟩
  · rw [empty, card_empty, Nat.cast_zero]
    positivity
  have bound : A ≤ d := by
    have h := (low i hi).trans (mul_le_mul_of_nonneg_right (cap i x) pos.le)
    rwa [div_mul_eq_mul_div, one_mul, le_div_iff₀ hA, one_mul] at h
  have sum : ∑ i ∈ U, a i x ≤ A :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun i _ _ => nn i x)).trans (rows x)
  calc
    _ = ∑ _i ∈ U, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ U, a i x * d := sum_le_sum low
    _ ≤ d * d := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (sum.trans bound) pos.le
    _ = _ := by unfold d; rw [two_mul j, pow_add]; ring

variable [DecidableEq C] (e : X → C)

def paletteTest (p : I × C) (x : X) := if e x = p.2 then a p.1 x else 0

omit [Fintype I] in
private theorem palette_hit {p : I × C} {x : X} {j : ℕ}
    (h : x ∈ block (paletteTest a e p) j) :
    e x = p.2 ∧ x ∈ block (a p.1) j := by
  by_cases eq : e x = p.2
  · exact ⟨eq, mem_block.mpr (by simpa only [paletteTest, ite_eq_left eq] using mem_block.mp h)⟩
  · have low := (mem_block.mp h).1
    rw [paletteTest, ite_eq_right eq] at low
    exact (low.not_ge (by positivity)).elim

theorem palette_incidence [Fintype C] (hA : 0 < A) (nn : ∀ i x, 0 ≤ a i x)
    (rows : ∀ x, ∑ i, a i x ≤ A) (cap : ∀ i x, a i x ≤ 1 / A) (x : X) (j : ℕ) :
    ((univ.filter fun p => x ∈ block (paletteTest a e p) j).card : ℝ) ≤
      4 * (2 : ℝ) ^ (2 * j) := by
  refine le_trans (Nat.cast_le.mpr ?_) (contact_incidence a hA nn rows cap x j)
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (palette_hit a e (mem_filter.mp hp).2).2⟩
  · intro p hp q hq same
    have left := (palette_hit a e (mem_filter.mp hp).2).1
    have right := (palette_hit a e (mem_filter.mp hq).2).1
    exact Prod.ext same (left.symm.trans right)

end
end TotalColoring.Divide
