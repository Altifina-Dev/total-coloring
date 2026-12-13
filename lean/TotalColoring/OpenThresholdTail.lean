import TotalColoring.OpenThresholdBounds

/-! The exponential moment at t = 1 gives the desired polynomial risk
for a constant mean with a logarithmic cap, or a mean and cap both
proportional to the order of a large set. -/

namespace TotalColoring.Oriented.System

open Real
noncomputable section

/-- The parameter m in the second alternative is the size of the set
to which the open-path test refers. -/
abbrev OpenCap (d k : ℕ) (M δ mean : ℝ) : Prop :=
  (mean ≤ M ∧ ⌊(log d) ^ 2⌋₊ ≤ k) ∨
    ∃ m : ℝ, 9 / 10 * d ≤ m ∧ mean ≤ 3 / 10 * δ * m ∧ ⌊4 * δ * m⌋₊ ≤ k

namespace OpenBound

variable {A M δ mean : ℝ} {d E k : ℕ}

theorem decay {x : ℝ} (ha : 0 < A) (hd : 0 < (d : ℝ))
    (h : x + (log A + E * log d) ≤ 0) :
    exp x ≤ 1 / (A * (d : ℝ) ^ E) := by
  apply (le_div_iff₀ (mul_pos ha (pow_pos hd E))).mpr
  have cmp := Real.exp_le_exp.mpr h
  rw [exp_add, exp_add, exp_log ha, exp_nat_mul, exp_log hd, exp_zero] at cmp
  exact cmp

theorem tail (ha : 1 ≤ A) (hm : 0 ≤ M) (hδ : 0 < δ)
    (large : threshold A E M δ ≤ d) (cap : OpenCap d k M δ mean) :
    ∃ b : ℝ, mean ≤ b ∧ exp ((exp 1 - 1) * b - 1 * k) ≤ 1 / (A * (d : ℝ) ^ E) := by
  obtain ⟨hd, square, linear⟩ := margins ha hm hδ large
  have ha' := zero_lt_one.trans_le ha
  have floor (x : ℝ) (hx : ⌊x⌋₊ ≤ k) : x < (k : ℝ) + 1 :=
    (Nat.lt_floor_add_one x).trans_le (add_le_add_left (Nat.cast_le.mpr hx) _)
  rcases cap with ⟨bound, size⟩ | ⟨m, big, bound, size⟩
  · refine ⟨M, bound, decay ha' hd ?_⟩
    linarith only [square, floor _ size, mul_le_mul_of_nonneg_right exp_one_lt_three.le hm]
  · have mp : 0 ≤ m := (by positivity : 0 ≤ (9 / 10 : ℝ) * d).trans big
    have mul := mul_le_mul_of_nonneg_left big hδ.le
    have upper := mul_le_mul_of_nonneg_right exp_one_lt_three.le (mul_nonneg hδ.le mp)
    refine ⟨3 / 10 * δ * m, bound, decay ha' hd ?_⟩
    linarith only [linear, floor _ size, mul, upper, hm, mul_nonneg hδ.le hd.le]

end OpenBound

end
end TotalColoring.Oriented.System
