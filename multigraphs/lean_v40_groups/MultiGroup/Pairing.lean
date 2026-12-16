import MultiTotal.Numbers
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
A finite list of degrees can be realized with distinct edge names if
the sum is even and no vertex needs more than half of it. Remove an
incidence from each of the two largest degrees. An unchosen vertex of
degree half the sum would force three such vertices, which is impossible
for a positive sum.

For a bipartite graph, pair the two sets of incidences by a bijection.
-/

namespace MultiTotal.Group

open Finset
open scoped Classical
noncomputable section

variable {V E : Type}

private def link (H : Graph V E) (x y : V) (ne : x ≠ y) : Graph V (Option E) where
  a := fun e => e.elim x H.a
  b := fun e => e.elim y H.b
  ne := by
    rintro (_ | e)
    · exact ne
    · exact H.ne e

private theorem link_degree [Fintype E] (H : Graph V E) (x y : V) (ne : x ≠ y) (v : V) :
    (link H x y ne).deg v = H.deg v + (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
  have old (e) : (link H x y ne).Inc v (some e) ↔ H.Inc v e := Iff.rfl
  have add : (link H x y ne).Inc v none ↔ x = v ∨ y = v := Iff.rfl
  simp only [Graph.deg, Graph.star, card_filter, Fintype.sum_option, old, add]
  by_cases a : x = v <;> by_cases b : y = v <;> simp [a,b] <;> grind

private theorem largest (a : V → ℕ) (S : Finset V) (pos : 0 < ∑ x ∈ S, a x) :
    ∃ x ∈ S, 0 < a x ∧ ∀ y ∈ S, a y ≤ a x := by
  have nonempty : S.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,sum_empty] at pos
    exact (lt_irrefl _ pos)
  obtain ⟨x,hx,maximal⟩ := S.exists_max_image a nonempty
  refine ⟨x,hx,?_,maximal⟩
  by_contra! h
  have zero := sum_eq_zero (s := S) (f := a) (fun y hy => Nat.eq_zero_of_le_zero
    ((maximal y hy).trans h))
  omega

variable [Fintype V]

private theorem realize_half (h : ℕ) (a : V → ℕ) (total : (∑ v, a v) = h + h)
    (cap : ∀ v, a v ≤ h) :
    ∃ (E : Type) (_ : Fintype E) (H : Graph V E), ∀ v, H.deg v = a v := by
  induction h generalizing a with
  | zero =>
    let H : Graph V Empty := ⟨Empty.elim,Empty.elim,fun e => e.elim⟩
    refine ⟨Empty,inferInstance,H,fun v => ?_⟩
    simp [Graph.deg,Graph.star,Nat.eq_zero_of_le_zero (cap v)]
  | succ h ih =>
    obtain ⟨x,hx,px,first⟩ := largest a univ (by omega)
    have sx := add_sum_erase univ a hx
    have ux := cap x
    obtain ⟨y,hy,py,second⟩ := largest a (univ.erase x) (by omega)
    have sy := add_sum_erase _ a hy
    have ne := (mem_erase.mp hy).1.symm
    let b (v) := a v - (if x = v then 1 else 0) - (if y = v then 1 else 0)
    have eq (v) : b v + (if x = v then 1 else 0) + (if y = v then 1 else 0) = a v := by
      unfold b
      by_cases i : x = v <;> by_cases j : y = v <;> simp [i,j] <;> grind
    have small : ∀ v, b v ≤ h := by
      intro v
      have le := cap v
      have cost := eq v
      by_cases i : x = v
      · rw [ite_eq_left i] at cost
        omega
      by_cases j : y = v
      · rw [ite_eq_left j] at cost
        omega
      have prev := first v (mem_univ _)
      have mem : v ∈ univ.erase x := mem_erase.mpr ⟨Ne.symm i,mem_univ _⟩
      have next := second v mem
      have last := single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨Ne.symm j,mem⟩)
      omega
    have sum : (∑ v, b v) = h + h := by
      have one (q : V) : (∑ v, if q = v then 1 else (0 : ℕ)) = 1 := by
        rw [sum_eq_single_of_mem q (mem_univ _)]
        · exact ite_eq_left rfl
        · exact fun _ _ hv => ite_eq_right (Ne.symm hv)
      have all := sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => eq v)
      rw [sum_add_distrib,sum_add_distrib,one,one,total] at all
      omega
    obtain ⟨E,inst,H,deg⟩ := ih b sum small
    exact ⟨Option E,inferInstance,link H x y ne,fun v => by rw [link_degree,deg,eq]⟩

theorem realize_degrees (a : V → ℕ) (parity : Even (∑ v, a v))
    (cap : ∀ v, 2 * a v ≤ ∑ x, a x) :
    ∃ (E : Type) (_ : Fintype E) (H : Graph V E), ∀ v, H.deg v = a v := by
  obtain ⟨h,total⟩ := parity
  exact realize_half h a total fun v => by have := cap v; omega

private theorem copies (a : V → ℕ) (x : V) :
    (∑ e : Σ v, Fin (a v), if e.1 = x then 1 else 0 : ℕ) = a x := by
  rw [Fintype.sum_sigma, sum_eq_single_of_mem x (mem_univ _)]
  · simp
  · intro y _ ne
    simp [ne]

theorem realize_pair {W : Type} [Fintype W] (a : V → ℕ) (b : W → ℕ)
    (tot : ∑ x, a x = ∑ y, b y) :
    ∃ (E : Type) (_ : Fintype E) (H : Graph (V ⊕ W) E),
      (∀ e, (H.a e).isLeft ∧ (H.b e).isRight) ∧
      (∀ x, H.deg (.inl x) = a x) ∧ ∀ y, H.deg (.inr y) = b y := by
  let L := Σ x, Fin (a x)
  let R := Σ y, Fin (b y)
  let f : L ≃ R := Fintype.equivOfCardEq (by simpa only [L,R,Fintype.card_sigma,
    Fintype.card_fin] using tot)
  let H : Graph (V ⊕ W) L :=
    ⟨fun e => .inl e.1,fun e => .inr (f e).1,fun _ => Sum.inl_ne_inr⟩
  refine ⟨L,inferInstance,H,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
  · intro x
    have eq (e : L) : H.Inc (.inl x) e ↔ e.1 = x := by simp [H,Graph.Inc]
    simp only [Graph.deg,Graph.star,card_filter,eq]
    exact copies a x
  · intro y
    have eq (e : L) : H.Inc (.inr y) e ↔ (f e).1 = y := by simp [H,Graph.Inc]
    simp only [Graph.deg,Graph.star,card_filter,eq]
    exact (f.sum_comp (fun e => if e.1 = y then 1 else (0 : ℕ))).trans (copies b y)

end
end MultiTotal.Group
