import MultiTotal.Density
import Mathlib.Data.Fintype.Sigma

/-!
The added names form a disjoint union. Both endpoints retain the index
of the block, and distinct copies of a parallel edge retain their names.
-/

namespace MultiTotal.Attach

open Finset Graph
open scoped Classical
noncomputable section

private theorem inside_iff {W E : Type} [Fintype E] {G : Graph W E} {S : Finset W} {e : E} :
    e ∈ G.inside S ↔ G.a e ∈ S ∧ G.b e ∈ S := by
  rw [inside,mem_filter,and_iff_right (mem_univ _)]

variable {I : Type} (V : Type)

section Nodes

variable (C : I → Type)

def node (i : I) : C i ↪ (V ⊕ Σ j, C j) :=
  (Function.Embedding.sigmaMk (β := C) i).trans Function.Embedding.inr

theorem node_tag {i j : I} {x : C i} {y : C j}
    (eq : node V C i x = node V C j y) : i = j :=
  congrArg Sigma.fst (Sum.inr.inj eq)

variable [∀ i, Fintype (C i)]

def block (i : I) : Finset (V ⊕ Σ j, C j) := univ.map (node V C i)

@[simp] theorem node_mem_block (i j : I) (x : C i) :
    node V C i x ∈ block V C j ↔ i = j := by
  constructor
  · intro hx
    obtain ⟨y,_,eq⟩ := mem_map.mp hx
    exact node_tag V C eq.symm
  · rintro rfl
    exact mem_map.mpr ⟨x,mem_univ _,rfl⟩

@[simp] theorem inl_notMem_block (i : I) (x : V) :
    Sum.inl x ∉ block V C i := by
  intro hx
  obtain ⟨_,_,eq⟩ := mem_map.mp hx
  exact Sum.inl_ne_inr eq.symm

theorem block_disjoint : Pairwise (fun i j => Disjoint (block V C i) (block V C j)) := by
  intro i j ne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨y,_,rfl⟩ := mem_map.mp hx
  exact ne ((node_mem_block V C i j y).mp hy)

end Nodes

variable {C F : I → Type} (H : ∀ i, Graph (C i) (F i))

def blocks : Graph (V ⊕ Σ i, C i) (Σ i, F i) where
  a e := node V C e.1 ((H e.1).a e.2)
  b e := node V C e.1 ((H e.1).b e.2)
  ne e h := (H e.1).ne e.2 ((node V C e.1).injective h)

@[simp] theorem blocks_a (i : I) (e : F i) :
    (blocks V H).a ⟨i,e⟩ = node V C i ((H i).a e) := rfl

@[simp] theorem blocks_b (i : I) (e : F i) :
    (blocks V H).b ⟨i,e⟩ = node V C i ((H i).b e) := rfl

@[simp] theorem blocks_inc (i : I) (x : C i) (e : F i) :
    (blocks V H).Inc (node V C i x) ⟨i,e⟩ ↔ (H i).Inc x e := by
  simp only [Inc,blocks_a,blocks_b,(node V C i).injective.eq_iff]

theorem blocks_tag {i j : I} {x : C i} {e : F j}
    (h : (blocks V H).Inc (node V C i x) ⟨j,e⟩) : j = i := by
  rcases h with ha | hb
  · exact node_tag V C (x := (H j).a e) ha
  · exact node_tag V C (x := (H j).b e) hb

variable [Fintype I] [∀ i, Fintype (F i)] [∀ i, Fintype (C i)]

theorem blocks_boundary (i : I) : (blocks V H).boundary (block V C i) = ∅ := by
  ext ⟨j,e⟩
  simp [boundary]

theorem blocks_inside (i : I) : (blocks V H).inside (block V C i) =
    univ.map (Function.Embedding.sigmaMk (β := F) i) := by
  ext ⟨j,e⟩
  rw [inside_iff,mem_map]
  simp only [mem_univ,true_and,blocks_a,blocks_b,node_mem_block,and_self]
  constructor
  · rintro rfl
    exact ⟨e,rfl⟩
  · rintro ⟨f,eq⟩
    exact congrArg Sigma.fst eq.symm

end
end MultiTotal.Attach
