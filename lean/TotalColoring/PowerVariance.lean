import TotalColoring.PowerChanges
import TotalColoring.EfronStein

/-! Efron–Stein applied to powers of the centered statistic. The
coordinate and its resampled copy contribute equal expectations. -/

namespace TotalColoring.Selection.Source
open Finset
noncomputable section

variable {P A : Type} [DecidableEq P] [Fintype P] [Fintype A]
    (D : Source P A) (f : (P → A) → ℝ)

def centered (x : P → A) := f x - D.law.avg f

def power (m : ℕ) (x : P → A) := D.centered f x ^ m

theorem change_power (p : P) (k : ℕ) :
    D.copies.avg (fun z => change (D.power f (k + 1)) p z ^ 2) ≤
      2 * ((k : ℝ) + 1) ^ 2 *
        D.copies.avg (fun z => D.power f (2 * k) z.1 * (change f p z) ^ 2) := by
  let G (z : Copies P A) := D.power f (2 * k) z.1 * change f p z ^ 2
  have point (z : Copies P A) : change (D.power f (k + 1)) p z ^ 2 ≤
      ((k : ℝ) + 1) ^ 2 * (G z + G (flipOn {p} z)) := by
    have le := power_change (D.centered f z.1) (D.centered f (flipOn {p} z).1) k
    unfold G change power
    rw [twice {p} z]
    refine le.trans_eq ?_
    unfold centered
    ring
  have cmp := D.copies.avg_le point
  rw [Law.avg_mul, Law.avg_add, D.flip_avg {p} G] at cmp
  exact cmp.trans_eq (by unfold G; ring)

theorem power_variance (k : ℕ) :
    D.law.variance (D.power f (k + 1)) ≤
      ((k : ℝ) + 1) ^ 2 * D.law.avg (fun x => D.power f (2 * k) x * D.psi f x) := by
  have start := (D.efron_stein (D.power f (k + 1))).trans
    (sum_le_sum (s := univ) (fun p _ => D.change_power f p k))
  rw [← mul_sum, mul_assoc] at start
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  refine start.trans_eq ?_
  unfold psi copies
  simp only [Law.avg_tensor, Law.avg_mul, mul_sum, Law.avg_sum]

end
end TotalColoring.Selection.Source
