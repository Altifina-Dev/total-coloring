import TotalColoring.SplitError
import Mathlib.Tactic.Ring

/-! A common threshold for the two selections of Lemma 7.6 and the
restoration estimates. The fourth root bounds the logarithm and is
also the ratio of the degree to its permitted error. -/

namespace MultiTotal.Protect

open Real TotalColoring.Split

structure FeeScale (d N : ℕ) (θ θ₁ z β γ a : ℝ) : Prop where
  hd : 2 ≤ d
  logs : 6 ≤ (log d)^2
  cap : (N+2)*d ≤ d^2
  he : err d ≤ d
  low : err d ≤ θ*d
  core : err d ≤ θ₁*d
  room : a + 4*(log d)^2 ≤ z*d/8
  change : 64*((log d)^2/z) ≤ 2*err d
  small : 200*((log d)^2/z) ≤ β*(γ*d)/6

theorem fee_scale (N : ℕ) {θ θ₁ z β γ : ℝ} (ht : 0 < θ) (ht' : 0 < θ₁)
    (hz : 0 < z) (hb : 0 < β) (hg : 0 < γ) (a : ℝ) (ha : 6 ≤ a) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, FeeScale d N θ θ₁ z β γ a := by
  let c := max (512/z) (max 2 (max (1/θ) (max (1/θ₁) (100/(β*γ)))))
  let cutoff := max a (4*c)
  refine ⟨max (N+2) ⌈exp cutoff⌉₊, ?_⟩
  intro d hd
  obtain ⟨big, high⟩ := max_le_iff.mp hd
  have ed : exp cutoff ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr high)
  have dp := (exp_pos _).trans_le ed
  have level : cutoff ≤ log d := by
    apply exp_le_exp.mp
    rwa [Real.exp_log dp]
  obtain ⟨base, large⟩ := max_le_iff.mp level
  have logs : a ≤ (log d)^2 := by linarith only [base, ha, sq_nonneg (log d - 1)]
  let u := (d : ℝ) ^ ((1 : ℝ) / 4)
  have up : 0 < u := rpow_pos_of_pos dp _
  have bound : log d ≤ 4*u := by
    have eq : log u = 1/4 * log d := log_rpow dp _
    linarith only [log_le_sub_one_of_pos up, eq]
  have cu : c ≤ u := by linarith only [bound, large]
  obtain ⟨uz, rest⟩ := max_le_iff.mp cu
  obtain ⟨two, more⟩ := max_le_iff.mp rest
  obtain ⟨ut, last⟩ := max_le_iff.mp more
  obtain ⟨ut', ub⟩ := max_le_iff.mp last
  have cube : u ^ 3 = err d := by
    unfold u err
    rw [← Real.rpow_mul_natCast dp.le]
    norm_num
  have product : u * err d = d := by
    unfold u err
    rw [← Real.rpow_add dp]
    norm_num
  have en : 0 ≤ err d := by rw [← cube]; positivity
  have twice := mul_le_mul_of_nonneg_right two en
  rw [product] at twice
  have scaled {a b : ℝ} (bp : 0 < b) (le : a / b ≤ u) : a * err d ≤ b*d := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ bp).mp le) en
    rwa [mul_right_comm u b, product, mul_comm (d : ℝ)] at h
  have square : (log d)^2 ≤ z * err d / 32 := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).mp uz) (sq_nonneg u)
    rw [← cube]
    linarith only [pow_le_pow_left₀ (by linarith only [ha, base]) bound 2, h]
  have normalized : (log d)^2 / z ≤ err d / 32 :=
    (div_le_iff₀ hz).mpr (by linarith only [square])
  refine ⟨by omega, ha.trans logs, ?_, by linarith only [twice, en], ?_, ?_, ?_, ?_, ?_⟩
  · rw [sq]
    exact Nat.mul_le_mul_right _ big
  · simpa only [one_mul] using scaled ht ut
  · simpa only [one_mul] using scaled ht' ut'
  · linarith only [logs, square, mul_le_mul_of_nonneg_left twice hz.le,
      mul_nonneg hz.le en]
  · linarith only [normalized]
  · linarith only [normalized, scaled (mul_pos hb hg) ub, en]

end MultiTotal.Protect
