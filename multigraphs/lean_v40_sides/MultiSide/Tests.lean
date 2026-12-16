import MultiAttach.Blocks
import MultiTotal.Balance
import TotalColoring.HostBoundary

/-!
# The common balancing family

Retain the original pairing on each surviving part. A set of
representatives is fixed by the pairing, including when that set
is empty. Repeated empty sets give a single fixed point.
-/

namespace MultiTotal.Side

open Finset Graph Attach TotalColoring.Host
open scoped Classical

variable {V I J : Type} [Fintype I] [Fintype J]
    (P : Parts I V) (nonempty : ∀ i, (P.part i).Nonempty)
    (kept : I → Prop) (compat : ∀ i, kept i → kept (P.opposite i))
    (C : J → Type) [∀ j, Fintype (C j)]
    (T : J → Finset (V ⊕ Σ j, C j)) (sub : ∀ j, T j ⊆ block V C j)

include nonempty compat sub

theorem tests_fixed :
    ∃ D : PairedParts (V ⊕ Σ j, C j),
      (∀ j, T j ∈ D.parts ∧ D.mate (T j) = T j) ∧
      (∀ i, kept i → (P.part i).map Function.Embedding.inl ∈ D.parts ∧
        D.mate ((P.part i).map Function.Embedding.inl) =
          (P.part (P.opposite i)).map Function.Embedding.inl) ∧
      ∀ x, P.exterior x → ∀ R ∈ D.blocks, Sum.inl x ∉ R := by
  let _ : DecidableEq (V ⊕ Σ j, C j) := Classical.typeDecidableEq _
  let old (i : I) : Finset (V ⊕ Σ j, C j) := (P.part i).map Function.Embedding.inl
  have inj : Function.Injective old := by
    intro i j eq
    obtain ⟨x,hx⟩ := nonempty i
    have same : P.part i = P.part j := map_injective Function.Embedding.inl eq
    exact P.unique hx (same ▸ hx)
  have cross (i : I) (j : J) : Disjoint (old i) (T j) := by
    apply disjoint_left.mpr
    intro y hy mem
    obtain ⟨x,_,rfl⟩ := mem_map.mp hy
    exact inl_notMem_block V C j x (sub j mem)
  let parts := (univ.filter kept).image old ∪ univ.image T
  have mem (S) : S ∈ parts ↔ (∃ i, kept i ∧ old i = S) ∨ ∃ j, T j = S := by
    simp [parts]
  let mate (S) := if h : ∃ i, old i = S then old (P.opposite h.choose) else S
  have left (i) : mate (old i) = old (P.opposite i) := by
    have h : ∃ j, old j = old i := ⟨i,rfl⟩
    unfold mate
    rw [dite_eq_left h,inj h.choose_spec]
  have right (j) : mate (T j) = T j := by
    have no : ¬∃ i, old i = T j := by
      rintro ⟨i,eq⟩
      obtain ⟨x,hx⟩ := nonempty i
      have here : Sum.inl x ∈ old i := mem_map.mpr ⟨x,hx,rfl⟩
      exact disjoint_left.mp (cross i j) here (eq ▸ here)
    unfold mate
    rw [dite_eq_right no]
  have dis : ∀ S ∈ parts, ∀ U ∈ parts, S ≠ U → Disjoint S U := by
    intro S hs U hu ne
    rcases (mem S).mp hs with ⟨i,_,rfl⟩ | ⟨i,rfl⟩ <;>
      rcases (mem U).mp hu with ⟨j,_,rfl⟩ | ⟨j,rfl⟩
    · exact (disjoint_map _).mpr (P.disjoint i j (fun eq => ne (congrArg old eq)))
    · exact cross i j
    · exact (cross j i).symm
    · exact (block_disjoint V C (fun eq => ne (congrArg T eq))).mono (sub i) (sub j)
  have closed : ∀ S ∈ parts, mate S ∈ parts := by
    intro S hs
    rcases (mem S).mp hs with ⟨i,hi,rfl⟩ | ⟨j,rfl⟩
    · rw [left]
      exact (mem _).mpr (.inl ⟨_,compat i hi,rfl⟩)
    · rwa [right]
  have inv : ∀ S ∈ parts, mate (mate S) = S := by
    intro S hs
    rcases (mem S).mp hs with ⟨i,_,rfl⟩ | ⟨j,rfl⟩
    · rw [left,left,P.inv]
    · rw [right,right]
  refine ⟨⟨parts,dis,mate,closed,inv⟩,
    fun j => ⟨(mem _).mpr (.inr ⟨j,rfl⟩),right j⟩,
    fun i hi => ⟨(mem _).mpr (.inl ⟨i,hi,rfl⟩),left i⟩,?_⟩
  intro x hx R hr
  have away (S) (hs : S ∈ parts) : Sum.inl x ∉ S := by
    rcases (mem S).mp hs with ⟨i,_,rfl⟩ | ⟨j,rfl⟩
    · exact fun h => hx i ((mem_map' Function.Embedding.inl).mp h)
    · exact fun h => inl_notMem_block V C j x (sub j h)
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hr
  exact fun h => (mem_union.mp h).elim (away S hs) (away _ (closed S hs))

theorem tests :
    ∃ D : PairedParts (V ⊕ Σ j, C j),
      (∀ j, T j ∈ D.parts) ∧
      (∀ i, kept i → (P.part i).map Function.Embedding.inl ∈ D.parts ∧
        D.mate ((P.part i).map Function.Embedding.inl) =
          (P.part (P.opposite i)).map Function.Embedding.inl) ∧
      ∀ x, P.exterior x → ∀ R ∈ D.blocks, Sum.inl x ∉ R := by
  obtain ⟨D,right,left,out⟩ := tests_fixed P nonempty kept compat C T sub
  exact ⟨D,fun j => (right j).1,left,out⟩

end MultiTotal.Side
