import MultiTotal.Divide
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Division stated directly in terms of the real parameter g. -/

namespace MultiTotal

open Finset
open scoped Classical

private theorem fourth_root {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x ∧ (x ^ (1 / 4 : ℝ)) ^ 3 = x ^ (3 / 4 : ℝ) := by
  constructor
  · rw [← Real.rpow_mul_natCast hx, show (1 / 4 : ℝ) * (↑(4 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  · rw [← Real.rpow_mul_natCast hx, show (1 / 4 : ℝ) * (↑(3 : ℕ) : ℝ) = 3 / 4 by norm_num]

/-- Lemma 2.6. A single assignment to the independent signs controls all
tests in both halves. No positive lower bound on the weights is required. -/
theorem divide_real {X I B : Type} [Fintype X] [Fintype I] [Fintype B] [DecidableEq B]
    (v : X → B) (label : X → Bool ≃ Bool) (w : I → X → ℝ)
    {g : ℝ} (hg : 10 ^ 8 ≤ g)
    (two : ∀ b, (univ.filter fun x => v x = b).card ≤ 2)
    (hw : ∀ i x, 0 ≤ w i x ∧ w i x ≤ 1) (total : ∀ i, ∑ x, w i x ≤ g + 100 * g ^ (3 / 4 : ℝ))
    (inc : ∀ x (j : ℕ), ((univ.filter fun i =>
      (1 / 2 : ℝ) ^ j / 2 < w i x ∧ w i x ≤ (1 / 2 : ℝ) ^ j).card : ℝ) ≤
      100 * g * (2 : ℝ) ^ (4 * j)) :
    ∃ f : B → Bool, ∀ i b,
      (∑ x, if label x (f (v x)) = b then w i x else 0) ≤
        g / 2 + 100 * (g / 2) ^ (3 / 4 : ℝ) := by
  have pos : 0 ≤ g := by linarith
  obtain ⟨s4, s3⟩ := fourth_root pos
  have half : 0 ≤ g / 2 := by positivity
  obtain ⟨r4, r3⟩ := fourth_root half
  have hs : 100 ≤ g ^ (1 / 4 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Real.rpow_nonneg pos _)
    rw [s4]
    linarith only [hg]
  rw [← r3]
  have result := divide v label w hs two hw
    (by intro i; rw [s4, s3]; exact total i)
    (by intro x j; rw [s4]; exact inc x j)
    (Real.rpow_nonneg half (1 / 4)) (by rw [r4, s4]; ring)
  rwa [r4] at result

end MultiTotal
