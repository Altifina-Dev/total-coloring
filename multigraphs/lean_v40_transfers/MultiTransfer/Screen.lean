import TotalColoring.FlowProtectAverage

/-! Section 9. Use the actual symmetric neighborhoods in J on the
live vertices. Only their degree and the path estimates enter here.
The normalized coefficients adapt the v66 calculation in FlowProtectCoef. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] {S : Finset V} {n d : ℕ} {τ₁ τ : ℝ}
    (D : System C S n (τ₁ / d) τ)

structure Screen (D : System C S n (τ₁ / d) τ) where
  near : V → Finset V
  sub : ∀ y, near y ⊆ S
  flip : ∀ {x y}, x ∈ S → y ∈ S → (x ∈ near y ↔ y ∈ near x)
  bound : ∀ x ∈ S, (near x).card ≤ d
  big : 5 ≤ d
  row : τ + 5 * τ₁ ≤ 1 / 2

variable (h : D.Screen)

def guardNear (y : V) : Finset V := h.near y

omit [Fintype C] in
theorem guardNear_sub (y : V) : D.guardNear h y ⊆ S := h.sub y

omit [Fintype C] in
theorem guardNear_flip {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    x ∈ D.guardNear h y ↔ y ∈ D.guardNear h x := h.flip hx hy

omit [Fintype C] in
theorem guardNear_size (y : V) (hy : y ∈ S) :
    ((D.guardNear h y).card : ℝ) ≤ d := Nat.cast_le.mpr (h.bound y hy)

def guardLocal (x : V) (c : C) (y : V) :=
  (if x ∈ D.guardNear h y then (1:ℝ) else 0) +
    ∑ v ∈ D.guardNear h y, mass D.weights c x v

def guardCoef (x : V) (c : C) (y : V) :=
  (D.guardLocal h x c y + ∑ k, mass D.weights k x y) / Fintype.card C

theorem guardCoef_nn (x : V) (c : C) (y : V) : 0 ≤ D.guardCoef h x c y := by
  unfold guardCoef guardLocal
  exact div_nonneg (add_nonneg (add_nonneg (by split <;> norm_num)
    (sum_nonneg fun v _ => D.protect_mass_nn c x v))
    (sum_nonneg fun k _ => D.protect_mass_nn k x y)) (Nat.cast_nonneg _)

theorem guardCoef_cap (ht : 0 ≤ τ) (half : d ≤ 2 * Fintype.card C)
    (x : V) (c : C) (y : V) (hy : y ∈ S) :
    D.guardCoef h x c y ≤ 5 / d := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 5) h.big)
  have rp : (0:ℝ) < Fintype.card C := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨c⟩)
  have half' : (d:ℝ) ≤ 2 * Fintype.card C := by exact_mod_cast half
  have localBound : D.guardLocal h x c y ≤ 2 := by
    refine le_trans (add_le_add (show (if x ∈ D.guardNear h y then (1:ℝ) else 0) ≤ 1 by
      split <;> norm_num) (D.protect_mass_le c x _)) (by norm_num)
  have all := sum_le_sum (s := univ) (fun k _ => D.entry k x y hy)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ dp] at all
  rw [guardCoef, div_le_div_iff₀ rp dp]
  linarith only [all, half', mul_le_mul_of_nonneg_right localBound dp.le,
    mul_le_mul_of_nonneg_left (show τ₁ ≤ 1 by linarith only [ht, h.row]) rp.le]

end
end TotalColoring.Oriented.System
