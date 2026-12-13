import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A degree threshold for the two open-path caps

The logarithm of the reciprocal risk is log A + E log d. Choose the
degree so that both (log d)² and δ d exceed this quantity by at least
2M + 1. The additive one pays for the integer part in either cap.
-/

namespace TotalColoring.Oriented.System.OpenBound

open Real
noncomputable section

theorem exp_one_lt_three : exp 1 < 3 := by
  have bound : exp (1 / 8) ≤ 1 / (1 - 1 / 8) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  calc
    exp 1 = exp (1 / 8) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (1 / (1 - 1 / 8)) ^ 8 := pow_le_pow_left₀ (exp_pos _).le bound 8
    _ < 3 := by norm_num

theorem log_square {d : ℝ} (hd : 0 < d) (nn : 0 ≤ log d) : (log d) ^ 2 ≤ 4 * d := by
  have half : log d / 2 ≤ exp (log d / 2) := by
    linarith only [Real.add_one_le_exp (log d / 2)]
  have sq := pow_le_pow_left₀ (by linarith only [nn] : 0 ≤ log d / 2) half 2
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (log d / 2) = log d by push_cast; ring,
    Real.exp_log hd] at sq
  linarith only [sq]

def threshold (A : ℝ) (E : ℕ) (M δ : ℝ) :=
  let J := (E : ℝ) + (log A + 2 * M + 1)
  ⌈exp (max J (4 * J / δ))⌉₊

variable {A M δ : ℝ} {d E : ℕ}

theorem margins (ha : 1 ≤ A) (hm : 0 ≤ M) (hδ : 0 < δ)
    (large : threshold A E M δ ≤ d) :
    0 < (d : ℝ) ∧
    log A + E * log d + 2 * M + 1 ≤ (log d) ^ 2 ∧
    log A + E * log d + 2 * M + 1 ≤ δ * d := by
  let J := (E : ℝ) + (log A + 2 * M + 1)
  have he : exp (max J (4 * J / δ)) ≤ d :=
    (Nat.le_ceil _).trans (by exact_mod_cast large)
  have hd := (exp_pos _).trans_le he
  have cmp : max J (4 * J / δ) ≤ log d := by
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log hd]
  obtain ⟨low, high⟩ := max_le_iff.mp cmp
  have base : 1 ≤ log A + 2 * M + 1 := by linarith only [Real.log_nonneg ha, hm]
  have one : 1 ≤ log d := by
    unfold J at low
    linarith only [low, base, Nat.cast_nonneg (α := ℝ) E]
  have nn := zero_le_one.trans one
  have pay : log A + E * log d + 2 * M + 1 ≤ J * log d := by
    unfold J
    linarith only [mul_le_mul_of_nonneg_left one (zero_le_one.trans base)]
  refine ⟨hd, pay.trans ?_, pay.trans ?_⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_right low nn
  · have step := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp high) nn
    have cap := mul_le_mul_of_nonneg_left (log_square hd nn) hδ.le
    linarith only [step, cap]

end
end TotalColoring.Oriented.System.OpenBound
