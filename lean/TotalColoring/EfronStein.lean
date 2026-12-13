import TotalColoring.Resample

/-! Efron–Stein by telescoping the covariance with a partially
resampled copy. This argument uses no conditional expectations. -/

namespace TotalColoring.Selection.Source
open Finset
noncomputable section

variable {P A : Type} [DecidableEq P] [Fintype P] [Fintype A]
    (D : Source P A) (f : (P → A) → ℝ)

theorem one_coordinate (U : Finset P) (p : P) (hp : p ∉ U) :
    2 * (D.potential f (insert p U) - D.potential f U) ≤
      D.copies.avg (fun z => change f p z ^ 2) := by
  let g (z : Copies P A) := f (flipOn U z).1 - f (flipOn (insert p U) z).1
  let h (z : Copies P A) := f z.1 * g z
  have one (z : Copies P A) : flipOn U (flipOn {p} z) = flipOn (insert p U) z := by
    rw [flip_disjoint U {p} (by simpa using hp), union_comm, singleton_union]
  have two (z : Copies P A) : flipOn (insert p U) (flipOn {p} z) = flipOn U z := by
    rw [← one, twice {p} z]
  have flip (z : Copies P A) : g (flipOn {p} z) = -g z := by
    unfold g
    rw [one, two]
    ring
  have diff : D.potential f (insert p U) - D.potential f U = D.copies.avg h := by
    rw [potential, potential, ← Law.avg_sub]
    congr 1
    funext z
    unfold h g
    ring
  have both : 2 * D.copies.avg h = D.copies.avg (fun z => change f p z * g z) := by
    rw [two_mul, ← D.flip_avg {p} h]
    conv_lhs => lhs; rw [D.flip_avg]
    rw [← Law.avg_add]
    congr 1
    funext z
    unfold h change
    rw [flip]
    ring
  have second : D.copies.avg (fun z => g z ^ 2) =
      D.copies.avg (fun z => change f p z ^ 2) := by
    rw [← D.flip_avg U (fun z => change f p z ^ 2)]
    congr 1
    funext z
    unfold change g
    rw [flip_disjoint {p} U (by simpa using hp), singleton_union]
  have point (z : Copies P A) : 2 * (change f p z * g z) ≤ change f p z ^ 2 + g z ^ 2 := by
    linarith only [sq_nonneg (change f p z - g z)]
  have sum := D.copies.avg_le point
  rw [Law.avg_mul, Law.avg_add, second] at sum
  rw [diff, both]
  linarith only [sum]

theorem efron_stein :
    2 * D.law.variance f ≤ ∑ p, D.copies.avg (fun z => change f p z ^ 2) := by
  suffices ∀ U : Finset P, 2 * D.potential f U ≤
      ∑ p ∈ U, D.copies.avg (fun z => change f p z ^ 2) by
    rw [← D.final_potential f]
    exact this univ
  intro U
  induction U using Finset.induction_on with
  | empty => simp [initial]
  | @insert p U hp ih =>
    rw [sum_insert hp]
    linarith only [ih, D.one_coordinate f U p hp]

def psi (x : P → A) := ∑ p, D.law.avg (fun y => change f p (x, y) ^ 2)

theorem psi_nonneg (x : P → A) : 0 ≤ D.psi f x := by
  refine sum_nonneg fun p _ => ?_
  unfold Law.avg
  exact sum_nonneg fun y hy => mul_nonneg (D.law.nonneg y hy) (sq_nonneg _)

theorem variance_bound : 2 * D.law.variance f ≤ D.law.avg (D.psi f) := by
  refine (D.efron_stein f).trans_eq ?_
  unfold psi copies
  rw [Law.avg_sum]
  exact sum_congr rfl fun _ _ => D.law.avg_tensor _

end
end TotalColoring.Selection.Source
