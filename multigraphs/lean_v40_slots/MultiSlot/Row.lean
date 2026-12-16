import MultiOwner.Result

/-! A row of classes and vertex slots at one part. The classes partition
the part. The restrictions of Lemma 12.1 provide a local matching. -/

namespace MultiTotal.Owners

open Finset
open scoped Classical
noncomputable section

variable {V E C : Type} [DecidableEq C]

structure Row (H : SimpleGraph V) (S : Finset V) (F : Finset C) (d g : ℕ) where
  n : ℕ
  classes : Fin n → Finset V
  slots : Fin n → C
  count : ClassCount S.card n d
  inside : ∀ i, classes i ⊆ S
  apart : Pairwise fun i j => Disjoint (classes i) (classes j)
  cover : ∀ v ∈ S, ∃ i, v ∈ classes i
  small : ∀ i, (classes i).card ≤ 2
  independent : ∀ i, ∀ x ∈ classes i, ∀ y ∈ classes i, ¬H.Adj x y
  avoid : ∀ i, slots i ∉ F
  cap : ∀ c, (univ.filter fun i => slots i = c).card ≤ 3*g

variable {H : SimpleGraph V} {S : Finset V} {F : Finset C} {d g : ℕ}

def Row.assigned (r : Row H S F d g) (f : V → C) : Prop :=
  ∃ σ : Equiv.Perm (Fin r.n), ∀ i, ∀ v ∈ r.classes i, f v = r.slots (σ i)

theorem Row.card_le (r : Row H S F d g) : r.n ≤ S.card := by
  rcases r.count with h | h <;> omega

theorem Row.unique (r : Row H S F d g) {x : V} {i j : Fin r.n}
    (hi : x ∈ r.classes i) (hj : x ∈ r.classes j) : i = j := by
  by_contra ne
  exact disjoint_left.mp (r.apart ne) hi hj

theorem Row.each (r : Row H S F d g) (f : V → C) (h : r.assigned f) (c : C) :
    (S.filter fun x => f x = c).card ≤ 2*(univ.filter fun i => r.slots i = c).card := by
  obtain ⟨σ,place⟩ := h
  let T := univ.filter fun i => r.slots i = c
  have sub : (S.filter fun x => f x = c) ⊆ T.biUnion (fun i => r.classes (σ.symm i)) := by
    intro x hx
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    obtain ⟨i,hi⟩ := r.cover x mem
    exact mem_biUnion.mpr ⟨σ i,mem_filter.mpr ⟨mem_univ _,(place i x hi).symm.trans eq⟩,
      by rw [Equiv.symm_apply_apply]; exact hi⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  exact (sum_le_sum (s := T) (fun i _ => r.small (σ.symm i))).trans_eq
    (by rw [sum_const,smul_eq_mul,mul_comm])

end
end MultiTotal.Owners
