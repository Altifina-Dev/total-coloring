import MultiTotalNext.RoundStage

/-!
## Side errors for one padding graph

Here q is the number of matchings selected in the stage, β is the
boundary parameter of the part, and γ is the early-stage parameter γ₁.
The two directed counts each cost their mean bound plus one error.
-/

namespace MultiTotal.Stage

open TotalColoring.Split
noncomputable section

def boundaryMean (d N q : ℕ) (β γ : ℝ) : ℝ :=
  12 * (q : ℝ) * β / (N * γ) + 200000 * (N : ℝ) * err d / γ

def sideError (d N q : ℕ) (β γ : ℝ) : ℝ :=
  26 * (q : ℝ) * β / (N * γ) + 500000 * (N : ℝ) * err d / γ

variable {d N q : ℕ} {β γ : ℝ}

theorem bias_le (dp : 0 < d) (np : 2 ≤ N) (qd : q ≤ d)
    (bn : 0 ≤ β) (gp : 0 < γ) (gl : γ ≤ 1) {l r : ℕ}
    (order : r ≤ l) (offset : (l : ℝ) - r ≤ β * d + 2) :
    0 ≤ (q : ℝ) * l / ((N * d : ℕ) : ℝ) - (q : ℝ) * r / ((N * d : ℕ) : ℝ) ∧
    (q : ℝ) * l / ((N * d : ℕ) : ℝ) - (q : ℝ) * r / ((N * d : ℕ) : ℝ) ≤
      (q : ℝ) * β / (N * γ) + 1 := by
  have pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have pd : (0 : ℝ) < d := Nat.cast_pos.mpr dp
  rw [← sub_div, ← mul_sub, Nat.cast_mul]
  constructor
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr order)))
      (by positivity)
  have a : (q : ℝ) * β / N ≤ (q : ℝ) * β / (N * γ) := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_of_le_one_right pos.le gl)
  refine le_trans ?_ (add_le_add_left a 1)
  rw [div_le_iff₀ (by positivity : 0 < (N : ℝ) * d), add_mul, one_mul, ← mul_assoc,
    div_mul_cancel₀ _ pos.ne']
  have two : 2 * (q : ℝ) ≤ (N : ℝ) * d := by
    exact_mod_cast (Nat.mul_le_mul np qd)
  linarith only [mul_le_mul_of_nonneg_left offset (Nat.cast_nonneg q), two]

theorem side_estimate (dp : 0 < d) (np : 2 ≤ N) (qd : q ≤ d)
    (bn : 0 ≤ β) (gp : 0 < γ) (gl : γ ≤ 1) {l r : ℕ}
    (order : r ≤ l) (offset : (l : ℝ) - r ≤ β * d + 2)
    {x y u v s t : ℝ} (balance : |x - y + u - v| ≤ s + t)
    (left : |u - q * (l : ℝ) / ((N * d : ℕ) : ℝ)| ≤ 17 * err d)
    (right : |v - q * (r : ℝ) / ((N * d : ℕ) : ℝ)| ≤ 17 * err d)
    (outgoing : s ≤ boundaryMean d N q β γ + err d)
    (incoming : t ≤ boundaryMean d N q β γ + err d) :
    |x - y| ≤ sideError d N q β γ := by
  obtain ⟨lo, hi⟩ := bias_le dp np qd bn gp gl order offset
  have one : 1 ≤ err d := by simpa [err] using err_mono dp
  have a : 0 ≤ (q : ℝ) * β / (N * γ) := by positivity
  have b : err d ≤ (N : ℝ) * err d / γ := by
    rw [le_div_iff₀ gp, mul_comm (err d)]
    exact mul_le_mul_of_nonneg_right
      (gl.trans (by exact_mod_cast (show 1 ≤ N by omega))) (by linarith only [one])
  have out := outgoing.trans_eq (show boundaryMean d N q β γ + err d =
      12 * ((q : ℝ) * β / (N * γ)) + 200000 * ((N : ℝ) * err d / γ) + err d by
    unfold boundaryMean
    ring)
  have inc : t ≤ 12 * ((q : ℝ) * β / (N * γ)) + 200000 * ((N : ℝ) * err d / γ) + err d :=
    incoming.trans_eq (by unfold boundaryMean; ring)
  apply le_trans _ (le_of_eq (show 26 * ((q : ℝ) * β / (N * γ)) +
      500000 * ((N : ℝ) * err d / γ) = sideError d N q β γ by unfold sideError; ring))
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp balance).1, (abs_le.mp balance).2,
    (abs_le.mp left).1, (abs_le.mp left).2, (abs_le.mp right).1, (abs_le.mp right).2,
    lo, hi, one, a, b, out, inc]

end
end MultiTotal.Stage
