import TotalColoring.SelectionLocalGrowth
import Mathlib.Tactic.Ring

/-! Section 8. Give the six counts used by the local lemma a common
polynomial bound. Its exponent comes from the fixed route length. -/

namespace TotalColoring.Flow

open Oriented.System
noncomputable section

structure HolderBounds (L : ℝ) (n r d c e : ℕ) : Prop where
  supportSize : (1+⌈L+2⌉₊)*d ≤ c*d^e
  coreSize : 2*d + 2*d*(100*d^2)*r ≤ c*d^e
  colors : r ≤ c*d^e
  testSize : 2*d ≤ c*d^e
  loadSize : max (⌈4002*L*(d:ℝ)⌉₊ * (r*routeCap n ((1+⌈L+2⌉₊)*d)))
    (100*d^2 * (r*routeCap n ((1+⌈L+2⌉₊)*d))) ≤ c*d^e
  uses : 2*(2*n+4)+2 + 2*d ≤ c*d^e

variable {d r i j c a x : ℕ}

private theorem lift_size (hd : 1 ≤ d) (bound : x ≤ a*d^i) (coef : a ≤ c) (exp : i ≤ j) :
    x ≤ c*d^j :=
  bound.trans (Nat.mul_le_mul coef (pow_le_pow_right₀ hd exp))

private theorem line_size (hd : 1 ≤ d) (bound : x ≤ a*d) (coef : a ≤ c) (exp : 1 ≤ j) :
    x ≤ c*d^j :=
  lift_size hd (by simpa only [pow_one] using bound : x ≤ a*d^1) coef exp

private theorem load_size (L : ℝ) (n : ℕ) (hd : 1 ≤ d) (rd : r ≤ d) :
    max (⌈4002*L*(d:ℝ)⌉₊ * (r*routeCap n ((1+⌈L+2⌉₊)*d)))
      (100*d^2 * (r*routeCap n ((1+⌈L+2⌉₊)*d))) ≤
      max ⌈4002*L⌉₊ 100 * routeCap n (1+⌈L+2⌉₊) * d^(3+(2*n+3)) := by
  let A := max ⌈4002*L⌉₊ 100
  let B := 1+⌈L+2⌉₊
  have large : A*d^2 ≥ ⌈4002*L*(d:ℝ)⌉₊ := by
    refine line_size hd ?_ (le_max_left _ _) (by decide)
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  have route : routeCap n (B*d) ≤ routeCap n B * d^(2*n+3) := by
    simpa only [one_mul] using Zones.routeCap_growth n hd
      (show B*d ≤ B*d^1 by simp)
  have count : A*d^2 * (r*routeCap n (B*d)) ≤ A * routeCap n B * d^(3+(2*n+3)) := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul rd route)).trans_eq ?_
    rw [pow_add]
    ring
  exact max_le ((Nat.mul_le_mul_right _ large).trans count)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))).trans count)

theorem holder_sizes (L : ℝ) (n : ℕ) :
    ∃ c e : ℕ, ∀ d ≥ 1, ∀ r ≤ d, HolderBounds L n r d c e := by
  let a := 1+⌈L+2⌉₊
  let b := max ⌈4002*L⌉₊ 100 * routeCap n a
  let c := a + 202 + b + (2*(2*n+4)+4)
  let e := 3+(2*n+3)
  refine ⟨c, e, ?_⟩
  intro d hd r rd
  have pos : 1 ≤ e := by unfold e; omega
  have core : 2*d + 2*d*(100*d^2)*r ≤ (2+200)*d^4 := by
    rw [add_mul]
    refine Nat.add_le_add (line_size hd le_rfl le_rfl (by decide)) ?_
    refine (Nat.mul_le_mul_left _ rd).trans_eq ?_
    ring
  have uses : 2*(2*n+4)+2 + 2*d ≤ (2*(2*n+4)+4)*d := by
    rw [show 2*(2*n+4)+4 = 2*(2*n+4)+2+2 by omega, add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hd) le_rfl
  refine ⟨line_size hd le_rfl ?_ pos, lift_size hd core ?_ ?_,
    line_size hd (show r ≤ 1*d by simpa using rd) ?_ pos,
    line_size hd le_rfl ?_ pos, lift_size hd (load_size L n hd rd) ?_ le_rfl,
    line_size hd uses ?_ pos⟩
  all_goals
    simp only [c, b, a, e]
    omega

end
end TotalColoring.Flow
