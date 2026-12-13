import TotalColoring.SpreadIncidence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Section 6. Neighborhoods and ordinary sides carry the same
reciprocal cube-root weight. Its dyadic level pays for all of the
sets containing a particular vertex. -/

namespace TotalColoring.Spread

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {d : ℕ}

def watchWeight (d : ℕ) (S : Finset V) (x : V) : ℝ :=
  if x ∈ S then 1 / (d : ℝ) ^ ((1 : ℝ) / 3) else 0

private theorem watch_range (hd : 1 ≤ d) (S : Finset V) (x : V) :
    0 ≤ watchWeight d S x ∧ watchWeight d S x ≤ 1 := by
  have one : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold watchWeight
  split
  · exact ⟨by positivity, div_le_one_of_le₀ (Real.one_le_rpow one (by norm_num)) (by positivity)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem level_bound (hd : 1 ≤ d) {j : ℕ}
    (low : (1 / 2 : ℝ) ^ j / 2 < 1 / (d : ℝ) ^ ((1 : ℝ) / 3)) :
    (d : ℝ) + 1 ≤ 16 * (2 : ℝ) ^ (3 * j) := by
  have one : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have dp := zero_lt_one.trans_le one
  rw [div_pow, one_pow, div_div, div_lt_div_iff₀ (by positivity) (by positivity),
    one_mul, one_mul] at low
  have cube := pow_le_pow_left₀ (Real.rpow_nonneg dp.le _) low.le 3
  rw [← Real.rpow_mul_natCast dp.le, show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one] at cube
  rw [Nat.mul_comm 3 j, pow_mul]
  linarith only [cube, one]

private theorem watch_few (U : Finset (Finset V)) (few : ∀ x, (U.filter fun S => x ∈ S).card ≤ d + 1)
    (hd : 1 ≤ d) (x : V) (j : ℕ) :
    ((univ.filter fun i : ↥U => (1 / 2 : ℝ) ^ j / 2 < watchWeight d i.val x ∧
      watchWeight d i.val x ≤ (1 / 2 : ℝ) ^ j).card : ℝ) ≤ 16 * (2 : ℝ) ^ (3 * j) := by
  let A := univ.filter fun i : ↥U => (1 / 2 : ℝ) ^ j / 2 < watchWeight d i.val x ∧
    watchWeight d i.val x ≤ (1 / 2 : ℝ) ^ j
  change (A.card : ℝ) ≤ _
  have hit (i : ↥U) (hi : i ∈ A) : x ∈ i.val := by
    have low := (mem_filter.mp hi).2.1
    by_contra miss
    rw [watchWeight, ite_eq_right miss] at low
    exact low.not_ge (by positivity)
  have size : A.card ≤ (U.filter fun S => x ∈ S).card := by
    apply card_le_card_of_injOn Subtype.val
    · exact fun i hi => mem_filter.mpr ⟨i.property, hit i hi⟩
    · exact Subtype.val_injective.injOn
  rcases A.eq_empty_or_nonempty with empty | ⟨i, hi⟩
  · rw [empty, card_empty, Nat.cast_zero]
    positivity
  have low := (mem_filter.mp hi).2.1
  rw [watchWeight, ite_eq_left (hit i hi)] at low
  exact le_trans (by exact_mod_cast size.trans (few x)) (level_bound hd low)

def watch (U : Finset (Finset V)) (few : ∀ x, (U.filter fun S => x ∈ S).card ≤ d + 1)
    (hd : 1 ≤ d) (w : Fin 3 → V → V → ℝ) (symm : ∀ i x y, w i x y = w i y x)
    (matrix : ∀ i x y, 0 ≤ w i x y ∧ w i x y ≤ 1) : Tests V ↥U where
  w := w
  a i := watchWeight d i.val
  symm := symm
  matrix := matrix
  other i := watch_range hd i.val
  few := watch_few U few hd

theorem watch_sum [Fintype V] (d : ℕ) (S : Finset V) (a : V → ℝ) :
    (∑ x, a x * watchWeight d S x) = (∑ x ∈ S, a x) / (d : ℝ) ^ ((1 : ℝ) / 3) := by
  simp only [watchWeight, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [← sum_mul, mul_one_div]

theorem watch_scale (γ : ℝ) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (a : V → ℝ),
      (∑ x ∈ S, a x) ≤ 7008 * d / γ → (∑ x, a x * watchWeight d S x) ≤ 3 * d := by
  let c := 7008 / γ
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨D, large⟩ := exists_nat_gt (c ^ 3)
  refine ⟨D, ?_⟩
  intro d hd V _ _ S a total
  have big := large.le.trans (Nat.cast_le.mpr hd)
  have dp : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) big
  have root := Real.rpow_le_rpow (by positivity) big (show 0 ≤ (1 : ℝ) / 3 by norm_num)
  rw [← Real.rpow_natCast_mul cp.le, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
    Real.rpow_one] at root
  rw [watch_sum, div_le_iff₀ (by positivity)]
  have scale : 7008 * (d : ℝ) / γ = c * d := by unfold c; ring
  linarith only [total, scale, mul_le_mul_of_nonneg_right root dp.le, mul_pos cp dp]

theorem watch_card (hd : 1 ≤ d) (S X : Finset V) {b : ℝ}
    (total : (∑ x ∈ X, watchWeight d S x) ≤ b) :
    ((S ∩ X).card : ℝ) ≤ b * (d : ℝ) ^ ((1 : ℝ) / 3) := by
  have dp : (0 : ℝ) < d := by exact_mod_cast show 0 < d from hd
  unfold watchWeight at total
  rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, nsmul_eq_mul,
    mul_one_div, div_le_iff₀ (by positivity)] at total
  exact total

end
end TotalColoring.Spread
