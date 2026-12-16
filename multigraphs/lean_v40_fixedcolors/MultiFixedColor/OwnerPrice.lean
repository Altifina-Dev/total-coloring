import MultiSlot.Price

/-! Scale the exchange weights by the guaranteed size of a part.
The bound on the number of common slots uses the original degree. -/

namespace MultiTotal.FixedColor

open Finset
open scoped Classical
noncomputable section

structure OwnerScale (a : ℝ) (g : ℕ) (w t lam : ℝ) : Prop where
  positive : 0 < a
  tp : 0 < t
  tl : t ≤ 1/40
  lp : 0 < lam
  lt : lam ≤ t
  root : 0 ≤ w
  row : 10^10*a*((g:ℝ)+10) ≤ t^2
  rare : 10^10*(g:ℝ)*w ≤ t*lam^2

variable {X : Type} [Fintype X] {a w t lam d : ℝ} {g : ℕ}

theorem owner_weights (h : OwnerScale a g w t lam) (dp : 0 < d)
    (size : (Fintype.card X:ℝ) ≤ 1.06*d)
    (R : Finset X) (ω : X → ℝ)
    (few : (R.card:ℝ) ≤ 13000*g*(w/t^2)*(t*d))
    (common : ∀ x ∉ R, ω x = 20) (rare : ∀ x ∈ R, ω x = 20/(lam/t/8)) :
    (∀ x, ω x/(t*d) ≤ 160/lam/d) ∧ ∑ x, (ω x/(t*d))^2 ≤ 500/(t^2*d) := by
  have lp := h.lp
  have tp := h.tp
  have eq : (20:ℝ)/(lam/t/8)/(t*d) = 160/lam/d := by field_simp; ring
  have bound (x) : ω x/(t*d) ≤ 160/lam/d := by
    by_cases hx : x ∈ R
    · exact (congrArg (· / (t*d)) (rare x hx)).trans_le eq.le
    rw [common x hx]
    field_simp
    linarith only [h.lt,tp]
  refine ⟨bound,?_⟩
  have point (x) : (ω x/(t*d))^2 ≤ (20/(t*d))^2 +
      if x ∈ R then (160/lam/d)^2 else 0 := by
    by_cases hx : x ∈ R
    · rw [ite_eq_left hx,rare x hx,eq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [ite_eq_right hx,common x hx,add_zero]
  have basic : (Fintype.card X:ℝ)*(20/(t*d))^2 ≤ 424/(t^2*d) := by
    field_simp
    linarith only [size]
  have cost : (R.card:ℝ)*t ≤ 13000*g*w*d := by
    refine (mul_le_mul_of_nonneg_right few tp.le).trans_eq ?_
    field_simp
  have small : (R.card:ℝ)*160^2 ≤ 76*lam^2*d := by
    apply le_of_mul_le_mul_left _ tp
    linarith only [cost,mul_le_mul_of_nonneg_right h.rare dp.le,mul_pos tp (mul_pos
      (sq_pos_of_pos lp) dp)]
  have extra : (R.card:ℝ)*(160/lam/d)^2 ≤ 76/(t^2*d) := by
    refine le_trans (b := 76/d) ?_ ?_
    · field_simp
      linarith only [small]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_of_le_one_left dp.le (pow_le_one₀ tp.le (by linarith only [h.tl]))
  apply (sum_le_sum (s := univ) (fun x _ => point x)).trans
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    nsmul_eq_mul,sum_const,nsmul_eq_mul]
  exact (add_le_add basic extra).trans_eq (by rw [← add_div]; norm_num)

theorem class_cost (h : OwnerScale a g w t lam) (dp : 0 < d) {b : ℝ}
    (degree : b ≤ 2*a*d) :
    b * (2 * ((3*g:ℕ):ℝ) * (500/(t^2*d))) ≤ 1/16 := by
  have tp := h.tp
  push_cast
  refine (mul_le_mul_of_nonneg_right degree (by positivity)).trans ?_
  field_simp
  linarith only [h.row,h.positive,sq_nonneg t]

theorem slot_cost (h : OwnerScale a g w t lam) (dp : 0 < d) {b : ℝ}
    (mass : b ≤ 100*w*d^2) :
    b * (2 * ((3*g:ℕ):ℝ) * (160/lam/d)^2) ≤ 1/16 := by
  have lp := h.lp
  push_cast
  refine (mul_le_mul_of_nonneg_right mass (by positivity)).trans ?_
  field_simp
  linarith only [h.rare,mul_le_mul_of_nonneg_right h.tl (sq_nonneg lam),sq_nonneg lam]

end
end MultiTotal.FixedColor
