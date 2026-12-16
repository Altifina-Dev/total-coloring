import TotalColoring.SlotsTightLoads
import Mathlib.Tactic.Ring

/-! Lemma 12.2. The classes and slots of each part are numbered
separately by the same indices. Take their disjoint union X. The
relation allow excludes assignments between different parts. -/

namespace MultiTotal.Owners

open Finset TotalColoring.Tight
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def swaps (allow : X → X → Prop) (p : Equiv.Perm X) (x : X) :=
  univ.filter fun y => y ≠ x ∧ allow y (p x) ∧ allow x (p y)

def cost (d : ℝ) (w : X → ℝ) (e : Event X) := 4 * w e.s * w e.t / d ^ 2

/-- Starting assignments are supplied by Lemma 12.1. The conclusion
avoids every forbidden pair, including pairs in a single part. -/
theorem exchanges (allow : X → X → Prop) (T : Finset (Event X))
    (d : ℝ) (hd : 0 < d) (w : X → ℝ) (hw : ∀ x, 0 < w x ∧ w x ≤ d / 4)
    (start : (assignments allow).Nonempty)
    (many : ∀ p ∈ assignments allow, ∀ x, 2 * d / w (p x) ≤ (swaps allow p x).card)
    (apart : ∀ e ∈ T, e.x ≠ e.y)
    (classes : ∀ x, (∑ e ∈ T, if e.x = x ∨ e.y = x then cost d w e else 0) < 1 / 100)
    (slots : ∀ x, (∑ e ∈ T, if e.s = x ∨ e.t = x then cost d w e else 0) < 1 / 100) :
    ∃ p ∈ assignments allow, ∀ e ∈ T, ¬e.occurs p := by
  let u := fun x => w x / d
  have pos (x : X) : 0 ≤ u x := (div_pos (hw _).1 hd).le
  have fee (e : Event X) : e.fee u ≤ cost d w e := by
    have eq : cost d w e = 2 * e.fee u := by
      unfold cost Event.fee u
      rw [div_mul_div_comm, ← mul_div_assoc, ← mul_div_assoc, pow_two]
      ring
    rw [eq]
    linarith only [Event.fee_nonneg pos e]
  have low (f : Event X → X) (P : Event X → X → Prop) [DecidableRel P]
      (hit : ∀ e, P e (f e)) (small : ∀ x, (∑ e ∈ T, if P e x then cost d w e else 0) < 1 / 100)
      (x : X) : Event.charged T u f x ≤ 1 / 16 := by
    apply le_trans _ ((small x).le.trans (show (1 : ℝ) / 100 ≤ 1 / 16 by norm_num))
    unfold Event.charged
    apply sum_le_sum
    intro e _
    by_cases h : f e = x
    · subst x
      rw [ite_eq_left rfl, ite_eq_left (hit e)]
      exact fee e
    · rw [ite_eq_right h]
      split
      · exact (Event.fee_nonneg pos e).trans (fee e)
      · exact le_rfl
  have light : Event.Light T u :=
    ⟨low Event.x (fun e x => e.x = x ∨ e.y = x) (fun _ => Or.inl rfl) classes,
     low Event.y (fun e x => e.x = x ∨ e.y = x) (fun _ => Or.inr rfl) classes,
     low Event.s (fun e x => e.s = x ∨ e.t = x) (fun _ => Or.inl rfl) slots,
     low Event.t (fun e x => e.s = x ∨ e.t = x) (fun _ => Or.inr rfl) slots⟩
  apply Event.Light.place T u light pos _ start apart
  intro p hp x z
  have sub : swaps allow p x ⊆ insert z (options allow p x z) := by
    intro y hy
    obtain ⟨hy, _, a, b⟩ := mem_filter.mp hy
    by_cases eq : y = z
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hy, eq, a, b⟩))
  have bound : ((swaps allow p x).card : ℝ) ≤ (options allow p x z).card + 1 := by
    exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)
  have size := (div_le_iff₀ (hw (p x)).1).mp (many p hp x)
  unfold u
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith only [size, mul_le_mul_of_nonneg_right bound (hw (p x)).1.le, (hw (p x)).2, hd]

end
end MultiTotal.Owners
