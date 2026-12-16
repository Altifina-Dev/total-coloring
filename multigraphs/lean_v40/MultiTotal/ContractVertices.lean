import MultiTotal.Numbers
import Mathlib.Data.Fintype.Option

/-!
# Vertices of a contraction

The new vertex is `none`. Every outside vertex retains its own name with
a proof of nonmembership in the contracted set.
-/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V : Type} (S : Finset V)

abbrev CVertex := Option {v // v ∉ S}

def collapse (v : V) : CVertex S :=
  if h : v ∈ S then none else some ⟨v, h⟩

@[simp] theorem collapse_none {v : V} : collapse S v = none ↔ v ∈ S := by
  unfold collapse
  split <;> simp_all

@[simp] theorem collapse_some {v : V} {w : {v // v ∉ S}} :
    collapse S v = some w ↔ v = w.val := by
  unfold collapse
  split
  · next h =>
    exact ⟨(fun h' => nomatch h'), fun eq => (w.property (eq ▸ h)).elim⟩
  · next h =>
    exact ⟨fun eq => congrArg Subtype.val (Option.some.inj eq),
      fun eq => congrArg some (Subtype.ext eq)⟩

variable [Fintype V] (X : Finset (CVertex S))

def liftSet : Finset V := univ.filter fun v => collapse S v ∈ X

@[simp] theorem mem_liftSet {v : V} : v ∈ liftSet S X ↔ collapse S v ∈ X := by
  simp [liftSet]

theorem subset_liftSet (hx : none ∈ X) : S ⊆ liftSet S X := by
  intro v hv
  rw [mem_liftSet, (collapse_none S).mpr hv]
  exact hx

theorem disjoint_liftSet (hx : none ∉ X) : Disjoint (liftSet S X) S := by
  apply disjoint_left.mpr
  intro v hv hs
  rw [mem_liftSet, (collapse_none S).mpr hs] at hv
  exact hx hv

theorem liftSet_diff : (liftSet S X \ S).card = (X.erase none).card := by
  refine card_bij (fun v _ => collapse S v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv, hs⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨fun h => hs ((collapse_none S).mp h), (mem_liftSet S X).mp hv⟩
  · intro v hv w _ eq
    let a : {v // v ∉ S} := ⟨v, (mem_sdiff.mp hv).2⟩
    have h : collapse S v = some a := (collapse_some S).mpr rfl
    exact ((collapse_some S).mp (eq.symm.trans h)).symm
  · rintro (_ | w) hw
    · exact ((mem_erase.mp hw).1 rfl).elim
    · have h : collapse S w.val = some w := (collapse_some S).mpr rfl
      refine ⟨w.val, mem_sdiff.mpr ⟨?_, w.property⟩, h⟩
      rw [mem_liftSet, h]
      exact (mem_erase.mp hw).2

theorem liftSet_card_of_mem (hx : none ∈ X) :
    (liftSet S X).card = X.card - 1 + S.card := by
  rw [← card_sdiff_add_card_eq_card (subset_liftSet S X hx), liftSet_diff,
    card_erase_of_mem hx]

theorem liftSet_card_of_notMem (hx : none ∉ X) : (liftSet S X).card = X.card := by
  have eq := liftSet_diff S X
  rw [sdiff_eq_self_of_disjoint (disjoint_liftSet S X hx), erase_eq_of_notMem hx] at eq
  exact eq

theorem contract_order (hs : 3 ≤ S.card) : Fintype.card (CVertex S) < Fintype.card V := by
  have eq := liftSet_card_of_mem S univ (mem_univ _)
  have all : liftSet S univ = univ := by ext v; simp
  rw [all, card_univ, card_univ] at eq
  omega

end
end MultiTotal.Graph
