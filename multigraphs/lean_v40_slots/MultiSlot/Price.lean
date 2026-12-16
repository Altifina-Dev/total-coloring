import MultiOwner.Result
import TotalColoring.SlotsTightAssignment

/-! The sum of squared slot weights controls collisions even at a
boundary edge joining two classes from the same part. -/

namespace MultiTotal.Owners

open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {α z l ρ ν d : ℝ} {g : ℕ}

theorem scaled_weights (h : Limits α g z l ρ ν) (dp : 0 < d)
    (size : (Fintype.card X:ℝ) ≤ 1.01*d)
    (R : Finset X) (w : X → ℝ)
    (few : (R.card:ℝ) ≤ 13000*g*z*d)
    (common : ∀ x ∉ R, w x = 20) (rare : ∀ x ∈ R, w x = 20/(l/8)) :
    (∀ x, w x/d ≤ 160/l/d) ∧ ∑ x, (w x/d)^2 ≤ 500/d := by
  have lp := h.width_pos
  have bound (x) : w x ≤ 160/l := by
    by_cases hx : x ∈ R
    · rw [rare x hx]
      exact le_of_eq (by field_simp; ring)
    rw [common x hx,le_div_iff₀ lp]
    linarith only [h.width_le]
  refine ⟨fun x => div_le_div_of_nonneg_right (bound x) dp.le,?_⟩
  have point (x) : (w x/d)^2 ≤ (20/d)^2 +
      if x ∈ R then (160/l/d)^2 else 0 := by
    by_cases hx : x ∈ R
    · rw [ite_eq_left hx,rare x hx,show (20:ℝ)/(l/8) = 160/l by field_simp; ring]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [ite_eq_right hx,common x hx,add_zero]
  have basic : (Fintype.card X:ℝ)*(20/d)^2 ≤ 404/d := by
    field_simp
    linarith only [size]
  have extra : (R.card:ℝ)*(160/l/d)^2 ≤ 96/d := by
    field_simp
    linarith only [few,mul_le_mul_of_nonneg_right h.rare dp.le,mul_pos (sq_pos_of_pos lp) dp]
  apply (sum_le_sum (s := univ) (fun x _ => point x)).trans
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    nsmul_eq_mul,sum_const,nsmul_eq_mul]
  exact (add_le_add basic extra).trans_eq (by rw [← add_div]; norm_num)

theorem at_class (h : Limits α g z l ρ ν) (dp : 0 < d) {b : ℝ}
    (degree : b ≤ 2*α*d) :
    b * (2 * ((3*g:ℕ):ℝ) * (500/d)) ≤ 1/16 := by
  push_cast
  refine (mul_le_mul_of_nonneg_right degree (by positivity)).trans ?_
  field_simp
  linarith only [h.row,h.positive]

theorem at_slot (h : Limits α g z l ρ ν) (dp : 0 < d) {b : ℝ}
    (mass : b ≤ 100*z*d^2) :
    b * (2 * ((3*g:ℕ):ℝ) * (160/l/d)^2) ≤ 1/16 := by
  have lp := h.width_pos
  push_cast
  refine (mul_le_mul_of_nonneg_right mass (by positivity)).trans ?_
  field_simp
  linarith only [h.rare,sq_nonneg l]

end
end MultiTotal.Owners
