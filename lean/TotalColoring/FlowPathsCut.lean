import TotalColoring.FlowCapacity

/-! A cut certificate for the retained simple paths. Three quarters
of each original row suffice for the flow argument. -/

namespace TotalColoring.Flow

open Finset
noncomputable section

variable {X Y : Type*} [Fintype Y]

open scoped Classical

variable {w : X → Y → ℝ} {u : ℝ}

theorem paths_cut (up : 0 ≤ u) (pos : ∀ x y, 0 ≤ w x y) (mass : ∀ x, 3/4 ≤ ∑ y, w x y)
    (spread : ∀ (S : Finset X) (Z : Finset Y), Z.card * u ≤ (S.card : ℝ) →
      ∑ x ∈ S, ∑ y ∈ Z, w x y ≤ S.card / (16:ℝ)) :
    Cuts (fun x y => 2 * w x y) u := by
  intro S Z
  by_cases large : (S.card : ℝ) ≤ Z.card*u
  · exact large.trans (le_add_of_nonneg_left (sum_nonneg fun x _ =>
      sum_nonneg fun y _ => mul_nonneg (by norm_num) (pos x y)))
  have total : (S.card : ℝ) * (3/4) ≤
      (∑ x ∈ S, ∑ y ∈ Z, w x y) + (∑ x ∈ S, ∑ y ∈ Zᶜ, w x y) := by
    rw [← sum_add_distrib]
    simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := S) (fun x _ => show 3/4 ≤
        (∑ y ∈ Z, w x y) + ∑ y ∈ Zᶜ, w x y by rw [sum_add_sum_compl]; exact mass x)
  simp only [← mul_sum]
  linarith only [total, spread S Z (not_le.mp large).le, Nat.cast_nonneg (α := ℝ) S.card,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) Z.card) up]

end
end TotalColoring.Flow
