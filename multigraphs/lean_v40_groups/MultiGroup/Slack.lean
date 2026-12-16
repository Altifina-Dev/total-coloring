import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-!
Prescribe the degree of the extra vertex and the total slack of
the representatives. Parity costs at most one unit after rounding
the real upper bound down.
-/

namespace MultiTotal.Group

structure Slack (p b : ℕ) (θ : ℝ) (z τ : ℕ) : Prop where
  degree : z = ⌊(1 / 2 - θ) * p⌋₊
  parity : Even (b + z + τ)
  maximal : ∀ t : ℕ, Even (b + z + t) → (t : ℝ) ≤ z - θ * p → t ≤ τ
  floor_lower : (1 / 2 - θ) * p - 1 < z
  floor_upper : (z : ℝ) ≤ (1 / 2 - θ) * p
  lower : (z : ℝ) - θ * p - 2 < τ
  upper : (τ : ℝ) ≤ z - θ * p
  low : (1 / 2 - 2 * θ) * p - 3 < τ
  high : (τ : ℝ) ≤ (1 / 2 - 2 * θ) * p
  gap : θ * p ≤ (z : ℝ) - τ
  room : (p : ℝ) - 2 * z + θ * p ≤ (p : ℝ) - z - τ
  room_three : 3 * θ * p ≤ (p : ℝ) - 2 * z + θ * p
  half : 2 * z ≤ p
  less : τ < z
  large : 41 * p + 100 ≤ 100 * τ

private theorem parity_floor (x : ℝ) (b : ℕ) (one : 1 ≤ x) :
    ∃ t : ℕ, Even (b + t) ∧ (∀ n : ℕ, Even (b + n) → (n : ℝ) ≤ x → n ≤ t) ∧
      x - 2 < t ∧ (t : ℝ) ≤ x := by
  let y := ⌊x⌋₊
  have yp : 1 ≤ y := Nat.le_floor (by simpa only [Nat.cast_one] using one)
  let t := y - (b + y) % 2
  have par : (b + t) % 2 = 0 := by unfold t; omega
  have up : t ≤ y := Nat.sub_le _ _
  have dn : y ≤ t + 1 := by unfold t; omega
  refine ⟨t,Nat.even_iff.mpr par,?_,?_,?_⟩
  · intro n even bound
    have le : n ≤ y := Nat.le_floor bound
    rw [Nat.even_iff] at even
    omega
  · have near : x < (y : ℝ) + 1 := Nat.lt_floor_add_one x
    have le : (y : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast dn
    linarith only [near,le]
  · exact (Nat.cast_le.mpr up).trans (Nat.floor_le (by linarith only [one]))

theorem slack_exists (p b : ℕ) {θ : ℝ} (hp : 100 ≤ p) (pos : 0 < θ) (small : θ ≤ 1 / 100) :
    ∃ z τ : ℕ, Slack p b θ z τ := by
  let z := ⌊(1 / 2 - θ) * p⌋₊
  have big : (100 : ℝ) ≤ p := by exact_mod_cast hp
  have pp : (0 : ℝ) < p := by linarith only [big]
  have tp := mul_pos pos pp
  have lim := mul_le_mul_of_nonneg_right small pp.le
  have dz : (z : ℝ) ≤ (1 / 2 - θ) * p :=
    Nat.floor_le (by linarith only [big,lim])
  have zl : (1 / 2 - θ) * p - 1 < z := by
    have near : (1 / 2 - θ) * p < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [near]
  obtain ⟨τ,par,maximal,lo,hi⟩ := parity_floor ((z : ℝ) - θ * p) (b + z)
    (by linarith only [big,zl,lim])
  have low : (1 / 2 - 2 * θ) * p - 3 < τ := by linarith only [lo,zl]
  refine ⟨z,τ,rfl,par,maximal,zl,dz,lo,hi,low,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [hi,dz]
  · linarith only [hi]
  · linarith only [hi]
  · linarith only [dz]
  · have h : 2 * (z : ℝ) ≤ p := by linarith only [dz,tp]
    exact_mod_cast h
  · exact Nat.cast_lt.mp (show (τ : ℝ) < z by linarith only [hi,tp])
  · have h : 41 * (p : ℝ) + 100 ≤ 100 * (τ : ℝ) := by linarith only [big,low,lim]
    exact_mod_cast h

namespace Slack

variable {p b z τ : ℕ} {θ : ℝ} (h : Slack p b θ z τ)

include h

theorem residual_even (even : Even p) (k : ℕ) : Even (k * p - b - z - τ) := by
  have par := Nat.even_iff.mp h.parity
  have total : Even (k * p) := by
    obtain ⟨a,ha⟩ := even
    exact ⟨k * a,by rw [ha,mul_add]⟩
  rw [Nat.even_iff] at total ⊢
  omega

theorem slack_per_group {k : ℕ} (size : 100 * k ≤ p) : k < τ := by
  have large := h.large
  omega

theorem gaps : θ * p ≤ (z : ℝ) - τ ∧ 3 * θ * p ≤ (p : ℝ) - z - τ :=
  ⟨h.gap,h.room_three.trans h.room⟩

theorem combined (big : 4 ≤ θ * p) :
    (1 - 4 * θ) * p ≤ (z : ℝ) + τ ∧ (1 - 4 * θ) * p ≤ (p : ℝ) - z + τ := by
  constructor
  · linarith only [h.floor_lower,h.low,big]
  · linarith only [h.floor_upper,h.low,big]

end Slack
end MultiTotal.Group
