import MultiType.Designate

/-!
# Omission counts after filling the remaining vertices

Each pair of nonadjacent vertices gives one omission on each side.
The extra vertex colors on a side supply unused slots on the opposite
side. The unused slots also include every initial slot left undesignated.
-/

namespace MultiTotal.Typed.Designation

open Finset

variable {C : Type} [Fintype C] {s : C → ℤ} {F H : Finset C} {mA mB g t : ℕ}
    {X Y : C → ℕ} (h : Designation s F H mA mB g X Y t)

include h

theorem apart (c : C) : X c = 0 ∨ Y c = 0 := by
  have := h.left c
  have := h.right c
  omega

theorem unused_totals (u v : C → ℕ)
    (fitA : t + (∑ c, X c) ≤ mA) (fitB : t + (∑ c, Y c) ≤ mB)
    (extraA : ∑ c, u c = mA - t - ∑ c, X c)
    (extraB : ∑ c, v c = mB - t - ∑ c, Y c) :
    (∑ c, ((-s c).toNat - X c + v c)) = mA ∧
      (∑ c, ((s c).toNat - Y c + u c)) = mB := by
  have xa := sum_le_sum (s := univ) (fun c _ => h.left c)
  have yb := sum_le_sum (s := univ) (fun c _ => h.right c)
  have ta := h.countA
  have tb := h.countB
  constructor
  · rw [sum_add_distrib,sum_tsub_distrib univ (fun c _ => h.left c),extraB]
    omega
  · rw [sum_add_distrib,sum_tsub_distrib univ (fun c _ => h.right c),extraA]
    omega

theorem balance (w u v : C → ℕ) (c : C) :
    ((X c + w c + u c : ℕ) : ℤ) + ((-s c).toNat - X c + v c : ℕ) -
      (Y c + w c + v c : ℕ) - ((s c).toNat - Y c + u c : ℕ) = -s c := by
  have := h.left c
  have := h.right c
  omega

theorem omitted (w u v : C → ℕ) {b : ℕ}
    (cap : ∀ c, (s c).natAbs ≤ g) (pair : ∀ c, w c ≤ 1)
    (left : ∀ c, u c ≤ b) (right : ∀ c, v c ≤ b) (c : C) :
    X c + w c + u c ≤ g+b+1 ∧ Y c + w c + v c ≤ g+b+1 ∧
      (-s c).toNat - X c + v c ≤ g+b ∧ (s c).toNat - Y c + u c ≤ g+b := by
  have := h.left c
  have := h.right c
  have := cap c
  have := pair c
  have := left c
  have := right c
  omega

end MultiTotal.Typed.Designation
