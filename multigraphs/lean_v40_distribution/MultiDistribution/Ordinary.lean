import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary weights of an ordinary grouped core

In Lemma 14.4 subtract the same correction from each sum of two
residual weights before dividing by the number of other representatives.
This gives the exact residual at each vertex and a lower bound on
every cut with at least two representatives on each side.
-/

namespace MultiTotal.Distribution

open Finset

theorem ordinary {V : Type} [Fintype V] [DecidableEq V] (B : Finset V) (b : V → ℝ)
    (size : 10000 ≤ B.card) (lo : ∀ x ∈ B, (0.99:ℝ) ≤ b x) (hi : ∀ x ∈ B, b x ≤ 1) :
    ∃ a : V → V → ℝ, (∀ x y, 0 ≤ a x y) ∧ (∀ x y, a x y = a y x) ∧
      (∀ x, a x x = 0) ∧ (∀ x y, a x y ≠ 0 → x ∈ B ∧ y ∈ B) ∧
      (∀ x ∈ B, (∑ y, a x y) = b x) ∧
      ∀ S ⊆ B, 2 ≤ S.card → 2 ≤ (B \ S).card →
        1 ≤ ∑ x ∈ S, ∑ y ∈ B \ S, a x y := by
  let n := (B.card:ℝ)
  let c := (∑ z ∈ B, b z)/(n-1)
  let a (x y : V) := if x ∈ B ∧ y ∈ B ∧ x ≠ y then (b x + b y - c)/(n-2) else 0
  have large : 10000 ≤ n := by unfold n; exact_mod_cast size
  have pos : 0 < n-2 := by linarith only [large]
  have total : (∑ z ∈ B, b z) = (n-1)*c := by
    exact (mul_div_cancel₀ _ (show n-1 ≠ 0 by linarith only [large])).symm
  have bound : c ≤ 1.03 := by
    have cap : (∑ z ∈ B, b z) ≤ n := by
      simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum hi
    apply (div_le_iff₀ (show 0 < n-1 by linarith only [large])).mpr
    linarith only [cap,large]
  have lower (x y : V) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) :
      0.95/(n-2) ≤ a x y := by
    rw [show a x y = (b x + b y - c)/(n-2) from ite_eq_left ⟨hx,hy,ne⟩]
    exact div_le_div_of_nonneg_right (by linarith only [lo x hx,lo y hy,bound]) pos.le
  refine ⟨a,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    by_cases h : x ∈ B ∧ y ∈ B ∧ x ≠ y
    · exact (div_nonneg (by norm_num) pos.le).trans (lower x y h.1 h.2.1 h.2.2)
    · exact le_of_eq (ite_eq_right h).symm
  · intro x y
    unfold a
    rw [add_comm (b x) (b y)]
    split <;> split <;> grind
  · intro x
    exact ite_eq_right fun h => h.2.2 rfl
  · intro x y h
    have mem : x ∈ B ∧ y ∈ B ∧ x ≠ y := by_contra fun off => h (ite_eq_right off)
    exact ⟨mem.1,mem.2.1⟩
  · intro x hx
    have count : ((B.erase x).card:ℝ) = n-1 := by
      rw [card_erase_of_mem hx,Nat.cast_sub (by omega),Nat.cast_one]
    have row : (∑ y ∈ B.erase x, b y) + b x = (n-1)*c := (sum_erase_add _ _ hx).trans total
    calc
      _ = ∑ y ∈ B.erase x, a x y := by
        refine (sum_subset (subset_univ _) ?_).symm
        exact fun _ _ h => ite_eq_right fun u => h (mem_erase.mpr ⟨u.2.2.symm,u.2.1⟩)
      _ = ∑ y ∈ B.erase x, (b x + b y - c)/(n-2) := by
        refine sum_congr rfl fun y hy => ?_
        exact ite_eq_left ⟨hx,(mem_erase.mp hy).2,(mem_erase.mp hy).1.symm⟩
      _ = b x := by
        rw [← sum_div,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
          nsmul_eq_mul,nsmul_eq_mul,count,div_eq_iff pos.ne']
        linarith only [row]
  · intro S sub hs ht
    have left : (2:ℝ) ≤ S.card := by exact_mod_cast hs
    have right : (2:ℝ) ≤ (B \ S).card := by exact_mod_cast ht
    have whole : ((B \ S).card:ℝ) + S.card = n := by
      unfold n
      exact_mod_cast card_sdiff_add_card_eq_card sub
    calc
      1 ≤ (S.card:ℝ) * (B \ S).card * 0.95 / (n-2) := by
        apply (le_div_iff₀ pos).mpr
        linarith only [mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right),whole,large]
      _ = ∑ _x ∈ S, ∑ _y ∈ B \ S, (0.95:ℝ)/(n-2) := by
        simp only [sum_const,nsmul_eq_mul]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
        obtain ⟨mem,off⟩ := mem_sdiff.mp hy
        exact lower x y (sub hx) mem (fun e => off (e ▸ hx))

end MultiTotal.Distribution
