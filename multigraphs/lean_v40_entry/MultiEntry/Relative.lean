import MultiFactors.Relative

/-! A single split uses the discrepancy at its input degree.
The output degree is the denominator of every relative error. -/

namespace MultiTotal.Division.Plan

open Finset TotalColoring.Split
open scoped Classical

variable {V E J : Type} [DecidableEq E] [Fintype V] {G : Graph V E} {p : ℕ}
    {P : Plan G J p} {A B : Finset E} {d k N j : ℕ} {z ε : ℝ}

private theorem divide_error (kp : 0 < k) {a b t : ℝ}
    (h : |b - (k:ℝ)/d*a| ≤ t) (ht : t ≤ ε*k) : |b/k - a/d| ≤ ε := by
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  apply (mul_le_mul_iff_left₀ pos).mp
  conv_lhs => rhs; rw [← abs_of_pos pos]
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ pos.ne']
  rw [show a/(d:ℝ)*k = (k:ℝ)/d*a by ring]
  exact h.trans ht

theorem Good.relative (h : P.Good A B d k N z) (zp : 0 < z) (kp : 0 < k)
    (room : 2 * price p j z ≤ ε*k) (small : 3 * err d ≤ ε*k) :
    P.Relative A B d k N j ε := by
  have budget : price p j z ≤ ε*k := by linarith only [room,price_pos p j zp]
  have cost := (price_large p j zp).1.trans budget
  refine ⟨h.sub,h.regular,fun x hx i => divide_error kp (h.classes x hx i) cost,
    fun x hx => divide_error kp (h.bags x hx) cost,
    fun x => divide_error kp (h.degree x) cost,fun i => divide_error kp (h.signs i) cost,
    fun t => divide_error kp (h.cells t) cost,?_,?_⟩
  · intro I hi
    have le := P.wall_error A B I 1 ((k:ℝ)/d) (a₁ p z)
      (fun t => by simpa only [one_mul] using h.cells t)
    rw [one_mul] at le
    refine divide_error kp le (le_trans ?_ budget)
    have a : (I.card:ℝ) ≤ j := Nat.cast_le.mpr hi
    have b : (I.card:ℝ)^2 ≤ (j:ℝ)^2 := by gcongr
    unfold price
    refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    apply mul_le_mul_of_nonneg_left _ (cost_pos p zp).le
    linarith only [a,b]
  · intro S sub hs
    apply divide_error kp (h.induced S sub hs)
    rw [mul_right_comm ε]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)

end MultiTotal.Division.Plan
