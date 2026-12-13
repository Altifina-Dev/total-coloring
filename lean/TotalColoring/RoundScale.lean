import TotalColoring.SplitError
import Mathlib.Analysis.Real.Sqrt

/-! The lower bound on the parent degree leaves enough edges in each
part for both the division threshold and the inherited gap. -/

namespace TotalColoring.Round

open Real

private theorem error_budget {β x : ℝ} (bp : 0 < β) (one : 1 ≤ x)
    (large : 360 / β ≤ x) {k : ℕ} (size : x ^ 5 ≤ k) :
    2 + 43 * Split.err k ≤ β / 8 * k := by
  let s := √(√(k : ℝ))
  have root : s ^ 4 = (k : ℝ) := by
    unfold s
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have xs : x ≤ s := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [← pow_mul, ← pow_mul, show 2 * 2 = 4 by rfl, root]
    exact (pow_le_pow_right₀ one (by decide : 4 ≤ 5)).trans size
  have sp := one.trans xs
  have budget := mul_le_mul_of_nonneg_right ((div_le_iff₀ bp).mp (large.trans xs))
    (pow_nonneg (zero_le_one.trans sp) 3)
  rw [Split.err_fourth sp root, ← root]
  linarith only [budget, one_le_pow₀ sp (n := 3)]

theorem scale (β γ : ℝ) (bp : 0 < β) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ q t k : ℕ, (q : ℝ) * (Real.log d) ^ 6 ≤ d →
      γ * d / 2 ≤ t → t ≤ q * (k + 2) →
      (Real.log d) ^ 5 ≤ k ∧ 0 < k ∧ 2 + 43 * Split.err k ≤ β / 8 * k := by
  let cutoff : ℝ := max 1 (max (6 / γ) (360 / β))
  refine ⟨⌈exp cutoff⌉₊, ?_⟩
  intro d hd q t k upper lower split
  have ed : exp cutoff ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have dp := (exp_pos _).trans_le ed
  let x := log d
  have large : cutoff ≤ x := by
    apply Real.exp_le_exp.mp
    unfold x
    rwa [Real.exp_log dp]
  obtain ⟨one, big⟩ := max_le_iff.mp large
  obtain ⟨hg, hb⟩ := max_le_iff.mp big
  have xn := zero_le_one.trans one
  have gx := (div_le_iff₀ gp).mp hg
  have ts : (t : ℝ) ≤ q * (k + 2 : ℝ) := by exact_mod_cast split
  have forced : 3 * x ^ 5 ≤ (k : ℝ) + 2 := by
    apply le_of_mul_le_mul_left _ dp
    calc
      _ ≤ γ * d / 2 * x ^ 6 := by
        linarith only [mul_le_mul_of_nonneg_right gx (mul_nonneg dp.le (pow_nonneg xn 5))]
      _ ≤ (t : ℝ) * x ^ 6 := mul_le_mul_of_nonneg_right lower (pow_nonneg xn _)
      _ ≤ (q * (k + 2 : ℝ)) * x ^ 6 := mul_le_mul_of_nonneg_right ts (pow_nonneg xn _)
      _ = (q * x ^ 6) * (k + 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right upper (by positivity)
  have size : x ^ 5 ≤ k := by linarith only [forced, one_le_pow₀ one (n := 5)]
  have pos : (0 : ℝ) < k := (zero_lt_one.trans_le (one_le_pow₀ one)).trans_le size
  exact ⟨size, by exact_mod_cast pos, error_budget bp one hb size⟩

end TotalColoring.Round
