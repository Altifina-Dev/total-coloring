import MultiTotal.OwnerRestriction

/-! Scale comparisons for the slot restrictions of Lemma 12.1.
Here z stands for the square root of the paper's small parameter β,
g for the bound parameter g₁, and l for λ. -/

namespace MultiTotal.Owners

open Finset
open scoped Classical

structure Limits (α g z l ρ ν : ℝ) : Prop where
  positive : 0 < α
  tiny : α ≤ 1/10000
  nonneg : 0 ≤ g
  row : 10^9*α*(g+10) ≤ 1
  width : l = α/4
  light : ν = l/20
  close : ρ ≤ l/100
  root : 0 ≤ z
  spread : 100*z ≤ ρ
  rare : 4*10^9*g*z ≤ l^2

namespace Limits

variable {α g z l ρ ν : ℝ} (h : Limits α g z l ρ ν)

include h

theorem width_pos : 0 < l := by linarith only [h.positive,h.width]
theorem width_le : l ≤ 1/100 := by linarith only [h.tiny,h.width]

theorem tight : 101*z + (1-l+2*ν) + l/8 ≤ 1-2*ρ := by
  linarith only [h.light,h.spread,h.close,h.width_pos]

theorem small : 2*z + (0.4+2*ν) + l/8 ≤ 0.48 := by
  linarith only [h.light,h.spread,h.close,h.width_le]

theorem special : 1/100 + l/8 ≤ 0.48 := by
  linarith only [h.width_le]

theorem slack : 12*α*g + 13000*(g*z) ≤ 0.01 := by
  have sq : l^2 ≤ 1 := by
    exact (pow_le_pow_left₀ h.width_pos.le (show l ≤ 1 by linarith only [h.width_le]) 2).trans
      (by norm_num)
  linarith only [h.positive,h.row,h.rare,sq]

theorem restrictions {d : ℝ} (dn : 0 ≤ d) :
    l/8*d ≤ d ∧ 48000*(g*z*d)*d ≤ (l/8*d)^2 ∧
    12*α*g*d + 13000*(g*z*d) ≤ 0.01*d := by
  refine ⟨mul_le_of_le_one_left dn (by linarith only [h.width_le]),?_,?_⟩
  · have eq : 48000*(g*z) ≤ (l/8)^2 := by linarith only [h.rare,sq_nonneg l]
    linarith only [mul_le_mul_of_nonneg_right eq (sq_nonneg d)]
  · linarith only [mul_le_mul_of_nonneg_right h.slack dn]

end Limits
end MultiTotal.Owners
