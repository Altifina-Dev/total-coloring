import MultiFactors.Margins
import MultiFactors.Rate

/-! Composition at a single halving. Errors in the parent are
multiplied by one half. -/

namespace MultiTotal.Division.Plan

open Finset Factor TotalColoring.Split
open scoped Classical

variable {V E J : Type} [DecidableEq E] [Fintype V] {G : Graph V E} {p : ℕ}
    {P : Plan G J p} {A U B : Finset E} {k m N : ℕ} {z : ℝ}

private theorem half_error (mp : 0 < m) {a u b s t : ℝ}
    (parent : |u - ((↑(2*m:ℕ):ℝ)/k)*a| ≤ s)
    (child : |b - ((m:ℝ)/(↑(2*m:ℕ):ℝ))*u| ≤ t) :
    |b - ((m:ℝ)/k)*a| ≤ t + s/2 := by
  have pos : (0:ℝ) < m := Nat.cast_pos.mpr mp
  rw [Nat.cast_mul,Nat.cast_ofNat,show (m:ℝ)/(2*m) = 1/2 by field_simp] at child
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] at parent
  have x := abs_le.mp child
  have y := abs_le.mp parent
  apply abs_le.mpr
  constructor <;> linarith only [x.1,x.2,y.1,y.2]

private theorem half_count (mp : 0 < m) {a u b t : ℝ}
    (parent : |u - ((↑(2*m:ℕ):ℝ)/k)*a| ≤ 2*t)
    (child : |b - ((m:ℝ)/(↑(2*m:ℕ):ℝ))*u| ≤ t) :
    |b - ((m:ℝ)/k)*a| ≤ 2*t :=
  (half_error mp parent child).trans_eq (by ring)

theorem Close.child (h : P.Close A U k (2*m) N z) (mp : 0 < m)
    (good : P.Good U B (2*m) m N z) : P.Close A B k m N z := by
  refine ⟨good.sub.trans h.sub,good.regular,
    fun x hx i => half_count mp (h.classes x hx i) (good.classes x hx i),
    fun x hx => half_count mp (h.bags x hx) (good.bags x hx),
    fun x => half_count mp (h.degree x) (good.degree x),
    fun i => half_count mp (h.signs i) (good.signs i),
    fun t => half_count mp (h.cells t) (good.cells t),?_⟩
  intro S sub size
  apply (half_error mp (h.induced S sub size) (good.induced S sub size)).trans
  have le := mul_le_mul_of_nonneg_right (half_rate m) (Nat.cast_nonneg (α := ℝ) S.card)
  linarith only [le]

end MultiTotal.Division.Plan
