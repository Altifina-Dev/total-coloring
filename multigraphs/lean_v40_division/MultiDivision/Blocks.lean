import MultiTotal.Balance
import Mathlib.Data.Fintype.Sum

/-!
The prescribed sets in Section 11 are the surviving parts of the old graph
and selected sets of representatives on the new vertices. Only the former
have nontrivial pairs. Vertices outside the prescribed sets remain outside
the unions used for the second balancing step.
-/

namespace MultiTotal.Graph.PairedParts

open Finset
open scoped Classical

variable {I V : Type} [Fintype I]

/-- Transport a pairing of indices to a pairing of disjoint nonempty sets.
Nonemptiness makes the index of a given set unique. -/
theorem realize (S : I → Finset V) (opp : I → I) (inv : Function.Involutive opp)
    (apart : Pairwise fun i j => Disjoint (S i) (S j)) (ne : ∀ i, (S i).Nonempty) :
    ∃ F : PairedParts V, (∀ i, S i ∈ F.parts) ∧ (∀ i, F.mate (S i) = S (opp i)) ∧
      ∀ x, (∀ i, x ∉ S i) → ∀ U ∈ F.blocks, x ∉ U := by
  have inj : Function.Injective S := by
    intro i j eq
    obtain ⟨x,hx⟩ := ne i
    exact by_contra fun h => disjoint_left.mp (apart h) hx (eq ▸ hx)
  let m (T : Finset V) := if h : ∃ i, S i = T then S (opp h.choose) else T
  have mate_eq (i : I) : m (S i) = S (opp i) := by
    have h : ∃ j, S j = S i := ⟨i,rfl⟩
    unfold m
    rw [dite_eq_left h,inj h.choose_spec]
  have mem (i : I) : S i ∈ univ.image S := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  let F : PairedParts V := {
    parts := univ.image S
    disj := by
      intro T ht U hu neq
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      exact apart (fun h => neq (congrArg S h))
    mate := m
    closed := by
      intro T ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      rw [mate_eq]
      exact mem _
    inv := by
      intro T ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      rw [mate_eq,mate_eq,inv i] }
  refine ⟨F,mem,mate_eq,?_⟩
  intro x out U hu
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  change x ∉ S i ∪ m (S i)
  rw [mate_eq]
  exact fun h => (mem_union.mp h).elim (out i) (out (opp i))

variable {J W : Type} [Fintype J]

/-- Omit empty sets on both sides. The old parts are omitted in pairs,
and each nonempty set of new representatives is a fixed point. -/
theorem realizeSum (S : I → Finset V) (opp : I → I) (inv : Function.Involutive opp)
    (apart : Pairwise fun i j => Disjoint (S i) (S j))
    (linked : ∀ i, (S i).Nonempty ↔ (S (opp i)).Nonempty)
    (R : J → Finset W) (sep : Pairwise fun i j => Disjoint (R i) (R j)) :
    ∃ F : PairedParts (V ⊕ W),
      (∀ i, (S i).Nonempty → (S i).map Function.Embedding.inl ∈ F.parts) ∧
      (∀ i, (S i).Nonempty →
        F.mate ((S i).map Function.Embedding.inl) = (S (opp i)).map Function.Embedding.inl) ∧
      (∀ j, (R j).Nonempty → (R j).map Function.Embedding.inr ∈ F.parts) ∧
      (∀ j, (R j).Nonempty →
        F.mate ((R j).map Function.Embedding.inr) = (R j).map Function.Embedding.inr) ∧
      ∀ x, (∀ i, x ∉ S i) → ∀ U ∈ F.blocks, Sum.inl x ∉ U := by
  let L := {i : I // (S i).Nonempty}
  let N := {j : J // (R j).Nonempty}
  let T : L ⊕ N → Finset (V ⊕ W) :=
    Sum.elim (fun i => (S i.val).map Function.Embedding.inl)
      (fun j => (R j.val).map Function.Embedding.inr)
  let o : L ⊕ N → L ⊕ N :=
    Sum.elim (fun i => .inl ⟨opp i.val,(linked i.val).mp i.property⟩) Sum.inr
  have undo : Function.Involutive o := by
    rintro (i | j)
    · exact congrArg Sum.inl (Subtype.ext (inv i.val))
    · rfl
  have cross (i : L) (j : N) : Disjoint (T (.inl i)) (T (.inr j)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,rfl⟩ := mem_map.mp hx
    obtain ⟨_,_,eq⟩ := mem_map.mp hy
    exact Sum.inl_ne_inr eq.symm
  have disj : Pairwise fun i j => Disjoint (T i) (T j) := by
    rintro (i | i) (j | j) h
    · exact (disjoint_map _).mpr (apart (fun eq => h (congrArg Sum.inl (Subtype.ext eq))))
    · exact cross i j
    · exact (cross j i).symm
    · exact (disjoint_map _).mpr (sep (fun eq => h (congrArg Sum.inr (Subtype.ext eq))))
  have pos : ∀ i, (T i).Nonempty := by
    rintro (i | j)
    · obtain ⟨x,hx⟩ := i.property
      exact ⟨.inl x,mem_map.mpr ⟨x,hx,rfl⟩⟩
    · obtain ⟨y,hy⟩ := j.property
      exact ⟨.inr y,mem_map.mpr ⟨y,hy,rfl⟩⟩
  obtain ⟨F,mem,paired,out⟩ := realize T o undo disj pos
  refine ⟨F,fun i hi => mem (.inl ⟨i,hi⟩),fun i hi => paired (.inl ⟨i,hi⟩),
    fun j hj => mem (.inr ⟨j,hj⟩),fun j hj => paired (.inr ⟨j,hj⟩),?_⟩
  intro x hx
  apply out
  rintro (i | j) h
  · obtain ⟨y,hy,eq⟩ := mem_map.mp h
    exact hx i.val (Sum.inl.inj eq ▸ hy)
  · obtain ⟨_,_,eq⟩ := mem_map.mp h
    exact Sum.inl_ne_inr eq.symm

end MultiTotal.Graph.PairedParts
