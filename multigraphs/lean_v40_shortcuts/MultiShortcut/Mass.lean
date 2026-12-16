import MultiShortcut.Numbers

/-! On each core the remaining mass of the larger side, or of
the ordinary part, gives a lower bound for the denominator. -/

namespace MultiTotal.Shortcut

open Finset Matrix TotalColoring.StoppedWalk Walk
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {A B : Finset V} {b : V → ℝ}

omit [DecidableEq V] in
theorem side_mass (low : ∀ x ∈ A, 0.999 ≤ b x) (hi : ∀ x ∈ A, b x ≤ 1) :
    0.999*(A.card:ℝ) ≤ ∑ x ∈ A, b x ∧ (∑ x ∈ A, b x) ≤ A.card := by
  constructor
  · have h := sum_le_sum low
    simpa only [sum_const,nsmul_eq_mul,mul_comm (A.card:ℝ)] using h
  · have h := sum_le_sum hi
    simpa only [sum_const,nsmul_eq_mul,mul_one] using h

theorem mass (low : ∀ x ∈ A ∪ B, 0.999 ≤ b x) (hi : ∀ x, b x ≤ 1) :
    0.999 * width A B ≤ max (∑ x ∈ A, b x) (∑ x ∈ B, b x) ∧
    max (∑ x ∈ A, b x) (∑ x ∈ B, b x) ≤ width A B := by
  obtain ⟨al,au⟩ := side_mass (A := A) (fun x hx => low x (mem_union_left _ hx)) (fun x _ => hi x)
  obtain ⟨bl,bu⟩ := side_mass (A := B) (fun x hx => low x (mem_union_right _ hx)) (fun x _ => hi x)
  refine ⟨?_,max_le_max au bu⟩
  unfold width
  rcases le_total (A.card:ℝ) B.card with h | h
  · rw [max_eq_right h]
    exact bl.trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact al.trans (le_max_left _ _)

omit [DecidableEq V] in
theorem width_one (empty : B = ∅) : width A B = A.card := by
  simp [width,empty]

omit [DecidableEq V] in
theorem mass_one (empty : B = ∅) (nn : ∀ x, 0 ≤ b x) :
    max (∑ x ∈ A, b x) (∑ x ∈ B, b x) = ∑ x ∈ A, b x := by
  rw [empty,sum_empty,max_eq_left (sum_nonneg fun x _ => nn x)]

end
end MultiTotal.Shortcut
