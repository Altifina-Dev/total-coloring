import TotalColoring.SplitEven
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Counting the exact equations in a weighted half

If all but one incidence in a degree equation are integral, the last
one must be integral too. Each active equation therefore uses at least
two free edges. An edge reaching outside the specified vertices uses at
most one incidence in these equations.
-/

namespace MultiTotal.Division.Half

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {E W : Type}

theorem bit_sum (D : Finset E) (p : E → ℝ) (bits : ∀ e ∈ D, p e = 0 ∨ p e = 1) :
    (∑ e ∈ D, p e) = ((D.filter fun e => p e = 1).card:ℝ) := by
  rw [card_filter,Nat.cast_sum]
  refine sum_congr rfl fun e he => ?_
  rcases bits e he with h | h <;> simp [h]

theorem two_free [DecidableEq E] (R : W → E → Prop) (A F : Finset E) (sub : F ⊆ A)
    (p : E → ℝ) (box : ∀ e ∈ F, 0 < p e ∧ p e < 1)
    (ends : ∀ e ∈ A, e ∉ F → p e = 0 ∨ p e = 1)
    (x : W) (even : Even (deg R A x))
    (balance : (∑ e ∈ A.filter (R x), p e) = (deg R A x:ℝ)/2)
    (pos : 0 < deg R F x) : 2 ≤ deg R F x := by
  by_contra! h
  have one : (F.filter (R x)).card = 1 := show deg R F x = 1 by omega
  obtain ⟨e,uniq⟩ := card_eq_one.mp one
  have mem : e ∈ F.filter (R x) := uniq.symm ▸ mem_singleton_self e
  have inside := box e (mem_filter.mp mem).1
  let D := A.filter (R x) \ F.filter (R x)
  have bits (j) (hj : j ∈ D) : p j = 0 ∨ p j = 1 := by
    obtain ⟨old,off⟩ := mem_sdiff.mp hj
    obtain ⟨ha,inc⟩ := mem_filter.mp old
    exact ends j ha fun hj => off (mem_filter.mpr ⟨hj,inc⟩)
  have count : (∑ j ∈ D, p j) + (∑ j ∈ F.filter (R x), p j) = (deg R A x:ℝ)/2 :=
    (sum_sdiff (filter_subset_filter (R x) sub)).trans balance
  obtain ⟨m,hm⟩ := even
  rw [bit_sum D p bits,uniq,sum_singleton,hm,Nat.cast_add] at count
  let n := (D.filter fun j => p j = 1).card
  change (n:ℝ) + p e = ((m:ℝ)+m)/2 at count
  have lt : n < m := Nat.cast_lt (α := ℝ) |>.mp (by linarith only [count,inside.1])
  have gap : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m from lt)
  linarith only [gap,count,inside.2]

variable [DecidableEq W] (l r : E → W) (X : Finset W) (F : Finset E)

def outer := F.filter fun e => ¬ (l e ∈ X ∧ r e ∈ X)

omit [DecidableEq W] in
def active := X.filter fun x => 0 < deg (incidence l r) F x

theorem row_count (apart : ∀ e f, l e ≠ r f)
    (low : ∀ x ∈ active l r X F, 2 ≤ deg (incidence l r) F x) :
    2*(active l r X F).card + (outer l r X F).card ≤ 2*F.card := by
  let H := active l r X F
  have cost (e : E) : (H.filter fun x => incidence l r x e).card +
      (if ¬ (l e ∈ X ∧ r e ∈ X) then 1 else 0) ≤ 2 := by
    have sub : (H.filter fun x => incidence l r x e) ⊆ {l e,r e} := by
      intro x hx
      rw [mem_insert,mem_singleton]
      exact ((incidence_ends l r apart e).2 x).mp (mem_filter.mp hx).2
    have size : ({l e,r e} : Finset W).card = 2 := by
      rw [card_insert_of_notMem (by simpa using apart e e),card_singleton]
    split
    · next off =>
      have strict : (H.filter fun x => incidence l r x e) ⊂ {l e,r e} := by
        refine ⟨sub,fun h => off ⟨?_,?_⟩⟩
        · exact (mem_filter.mp (mem_filter.mp (h (mem_insert_self ..))).1).1
        · exact (mem_filter.mp (mem_filter.mp (h (mem_insert_of_mem (mem_singleton_self _)))).1).1
      exact (card_lt_card strict).trans_eq size
    · simpa only [add_zero] using (card_le_card sub).trans_eq size
  have lower : 2*H.card ≤ ∑ x ∈ H, deg (incidence l r) F x := by
    simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum low
  refine (Nat.add_le_add_right lower _).trans ?_
  simp only [outer,deg,card_filter]
  rw [sum_comm,← sum_add_distrib]
  have pay := sum_le_sum (s := F) (fun e _ => cost e)
  simpa only [card_filter,sum_const,smul_eq_mul,mul_comm] using pay

end
end MultiTotal.Division.Half
