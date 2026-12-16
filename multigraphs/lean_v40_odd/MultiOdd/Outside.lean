import MultiOdd.Potential

/-! For a set avoiding all replacement groups use the surviving
reserve. At a paired vertex its lost virtual incidences can be
paid for with slack. Small sets use just the multiplicity bound. -/

namespace MultiTotal.Odd

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E) (p : ℕ)

theorem sum_reserve (R : Finset E) (U : Finset V) :
    (∑ x ∈ U, (G.star R x).card) =
      2 * (G.inside U ∩ R).card + (G.boundary U ∩ R).card := by
  have count (D : Finset E) : (D ∩ R).card = ∑ e ∈ R, if e ∈ D then 1 else 0 := by
    rw [inter_comm,← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact congrArg Finset.card (by ext; simp)
  rw [G.sum_inc,count,count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases a : G.a e ∈ U <;> by_cases b : G.b e ∈ U <;>
    simp [Graph.inside,Graph.boundary,a,b]

structure Outside (O : Finset V) (R : Finset E) (d₀ loss β : ℝ) : Prop where
  degree : ∀ x ∈ O, d₀ - loss ≤ slack G p x + (G.star R x).card
  gap : ∀ U ⊆ O, U.card < p →
    2 * ((G.inside U ∩ R).card:ℝ) ≤ (1 - β/2) * d₀ * U.card
  scale : 2 ≤ β*d₀/2 - loss

variable {G p} {O U : Finset V} {R : Finset E} {d₀ loss β : ℝ}

theorem Outside.lower (h : Outside G p O R d₀ loss β) (sub : U ⊆ O) (few : U.card < p) :
    (β*d₀/2 - loss)*U.card ≤ phi G p U := by
  have deg := sum_le_sum (s := U) (fun x hx => h.degree x (sub hx))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← Nat.cast_sum,sum_reserve,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at deg
  have cut : ((G.boundary U ∩ R).card:ℝ) ≤ (G.boundary U).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_left)
  unfold phi
  linarith only [deg,cut,h.gap U sub few]

theorem Outside.test (h : Outside G p O R d₀ loss β) (thin : Thin G O)
    (deg : ∀ x, G.deg x + 1 ≤ p) (pos : 1 ≤ U.card) (sub : U ⊆ O) :
    (p:ℝ) ≤ phi G p U := by
  by_cases big : p ≤ U.card
  · exact large G p deg big
  by_cases few : 2*U.card ≤ p
  · exact short G p (thin.mono sub) pos few
  have enough : (p:ℝ) ≤ 2*U.card := by
    exact_mod_cast (show p ≤ 2*U.card by omega)
  exact enough.trans ((mul_le_mul_of_nonneg_right h.scale
    (Nat.cast_nonneg (α := ℝ) U.card)).trans (h.lower sub (lt_of_not_ge big)))

theorem outside_scale {γ d power : ℝ} (pos : 0 ≤ β) (low : γ*d/5 ≤ d₀)
    (power_cost : loss ≤ 2 + 7*power) (small : 2 + 7*power ≤ β*γ*d/20)
    (big : 40 ≤ β*γ*d) : 2 ≤ β*d₀/2 - loss := by
  linarith only [mul_le_mul_of_nonneg_left low pos,power_cost,small,big]

end
end MultiTotal.Odd
