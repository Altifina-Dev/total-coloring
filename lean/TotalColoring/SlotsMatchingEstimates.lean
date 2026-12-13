import TotalColoring.SlotsMatchingSimultaneous

/-!
# Parameters for the large ordinary cores

Here K is the coefficient in the upper bound Kd on the order. The
application takes K = λ + 2. A cubic lower bound for the reciprocal
discount gives an explicit degree threshold for simultaneous coverage.
-/

namespace TotalColoring.LargeCore

open Finset
noncomputable section

def savings (K : ℝ) (j : ℕ) := 1 / (30 * (j : ℝ)^3 * K^2)

def threshold (K : ℝ) (j : ℕ) : ℕ :=
  max (20 * j ^ 3) (max 100 (max ⌈20 / savings K j⌉₊ ⌈K / (savings K j / 150)^3⌉₊))

def uniformThreshold (K : ℝ) (J : ℕ) : ℕ := (range (J + 1)).sup (threshold K)

theorem threshold_le {K : ℝ} {j J : ℕ} (hj : j ≤ J) :
    threshold K j ≤ uniformThreshold K J :=
  le_sup (f := threshold K) (mem_range.mpr (Nat.lt_succ_of_le hj))

variable {K : ℝ} {d j : ℕ}

theorem savings_pos (big : 100 ≤ K) (pos : 0 < j) : 0 < savings K j := by
  have : 0 < K := by linarith
  unfold savings
  positivity

theorem savings_small (big : 100 ≤ K) (pos : 0 < j) :
    savings K j ≤ 1 / 5 ∧ 5 * (j : ℝ)^3 * savings K j ≤ 1 := by
  have k : 1 ≤ K^2 := by nlinarith
  have one : (1 : ℝ) ≤ (j : ℝ)^3 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ j from pos))
  have p := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 30 * (j : ℝ)^3)
  have den : 0 < 30 * (j : ℝ)^3 * K^2 := by linarith
  unfold savings
  constructor
  · rw [div_le_div_iff₀ den (by norm_num : (0 : ℝ) < 5)]
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ den]
    linarith

theorem tail_bound {R : ℝ} (high : 20 ≤ R) {N : ℝ} (bound : N ≤ (R / 150)^3) :
    (⌊R / 4⌋₊ : ℝ) + 1 < R / 2 ∧ N * (9/10 : ℝ)^⌊R / 4⌋₊ ≤ 1 := by
  let h := ⌊R / 4⌋₊
  let q := h / 3
  have frac : (h : ℝ) < R / 4 + 1 := by
    have := Nat.floor_le (show 0 ≤ R / 4 by linarith)
    unfold h
    linarith
  have round : R / 4 < (h : ℝ) + 1 := Nat.lt_floor_add_one _
  have split : (h : ℝ) ≤ 3 * (q : ℝ) + 2 := by
    exact_mod_cast (show h ≤ 3 * q + 2 by unfold q; omega)
  have step : R / 150 ≤ (10/9 : ℝ)^q := by
    have b := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/9 by norm_num) q
    norm_num at b
    linarith only [b, round, split, high]
  have growth : N ≤ (10/9 : ℝ)^h := by
    apply bound.trans
    have le := pow_le_pow_left₀ (show 0 ≤ R / 150 by linarith) step 3
    rw [← pow_mul] at le
    exact le.trans (pow_le_pow_right₀ (by norm_num) (by unfold q; omega))
  refine ⟨by change (h : ℝ) + 1 < _; linarith, ?_⟩
  apply (mul_le_mul_of_nonneg_right growth
    (by positivity : (0 : ℝ) ≤ (9/10 : ℝ)^h)).trans
  rw [← mul_pow]
  norm_num

theorem coverage_params (big : 100 ≤ K) (pos : 0 < j) (large : threshold K j ≤ d)
    {t : ℕ} (count : (t : ℝ) ≤ K * d) :
    let R := savings K j * d
    (⌊R / 4⌋₊ : ℝ) + 1 < R / 2 ∧ (t : ℝ) * (d / 4 : ℕ) * (9/10 : ℝ)^⌊R / 4⌋₊ ≤ 1 := by
  have ceil := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp large).2).2)
  have s := savings_pos big pos
  have high := (div_le_iff₀ s).mp (Nat.le_of_ceil_le ceil.1)
  have grow := (div_le_iff₀ (by positivity : 0 < (savings K j / 150)^3)).mp
    (Nat.le_of_ceil_le ceil.2)
  apply tail_bound (by linarith only [high] : 20 ≤ savings K j * d)
  have cap : ((d / 4 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.div_le_self d 4
  have k : 0 ≤ K := by linarith
  calc
    _ ≤ K * d * d := mul_le_mul count cap (by positivity) (by positivity)
    _ = K * (d : ℝ)^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right grow (sq_nonneg (d : ℝ))).trans_eq (by ring)

theorem coverage_budget (big : 100 ≤ K) (pos : 0 < j) (large : 100 ≤ d)
    {m n : ℕ} (size : (m : ℝ) ≤ K * d) (lower : d^2 ≤ 3 * j^3 * n) :
    9 * (savings K j * d) * ((m : ℝ)^2 + 4 * (m : ℝ) * (d / 4 : ℕ)) ≤
      4 * ((d / 4 : ℕ) : ℝ) * n := by
  let s := d / 4
  have k : 0 < K := by linarith
  have lo : 24 * (d : ℝ) ≤ 100 * (s : ℝ) := by
    exact_mod_cast (show 24 * d ≤ 100 * s by unfold s; omega)
  have hi : 4 * (s : ℝ) ≤ d := by exact_mod_cast (show 4 * s ≤ d by unfold s; omega)
  have r : 100 * K ≤ K^2 := by nlinarith
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) size 2
  have part := mul_le_mul size hi (by positivity) (by positivity)
  have denom : 100 * ((m : ℝ)^2 + 4 * (m : ℝ) * s) ≤ 101 * K^2 * (d : ℝ)^2 := by
    linarith only [sq, part, mul_le_mul_of_nonneg_right r (sq_nonneg (d : ℝ))]
  have low : (d : ℝ)^2 ≤ 3 * (j : ℝ)^3 * (n : ℝ) := by exact_mod_cast lower
  have scale : 0 < 30 * (j : ℝ)^3 * K^2 := by positivity
  have id : 30 * (j : ℝ)^3 * K^2 * savings K j = 1 := by
    unfold savings
    field_simp
  apply le_of_mul_le_mul_left _ scale
  change _ ≤ 30 * (j : ℝ)^3 * K^2 * (4 * (s : ℝ) * n)
  rw [show 30 * (j : ℝ)^3 * K^2 *
      (9 * (savings K j * d) * ((m : ℝ)^2 + 4 * (m : ℝ) * s)) =
      9 * (d : ℝ) * ((m : ℝ)^2 + 4 * (m : ℝ) * s) by
        linear_combination 9 * (d : ℝ) * ((m : ℝ)^2 + 4 * (m : ℝ) * s) * id]
  have prod := mul_le_mul lo low (sq_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right denom (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left prod (sq_nonneg K),
    show 0 ≤ K^2 * (d : ℝ)^3 by positivity]

end

end TotalColoring.LargeCore
