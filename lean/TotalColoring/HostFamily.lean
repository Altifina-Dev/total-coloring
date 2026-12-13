import TotalColoring.HostPairs

/-!
# Indexing the final parts

Index a part by its core and an ordered pair of opposite sides. Reversing
the order is the opposite-part involution. Equal sides yield just one
index, so an ordinary core receives just one replacement graph.
-/

namespace TotalColoring.Host

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V I : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {L : ℝ} {C : I → Finset V × Finset V} {U : I → Finset V}

structure PairFamily (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (L : ℝ)
    (C : I → Finset V × Finset V) (U : I → Finset V) : Prop where
  union : ∀ i, (C i).1 ∪ (C i).2 = U i
  disjoint : ∀ i j, i ≠ j → Disjoint (U i) (U j)
  shape : ∀ i, (C i).1 = (C i).2 ∨ Disjoint (C i).1 (C i).2
  left : ∀ i, SideBound G d L (C i).1 (C i).2
  right : ∀ i, SideBound G d L (C i).2 (C i).1

namespace PairFamily

abbrev Index (C : I → Finset V × Finset V) :=
  Σ i : I, {p : Finset V × Finset V // p = C i ∨ p = (C i).swap}

def reverse (a : Index C) : Index C :=
  ⟨a.1, a.2.val.swap, by
    rcases a.2.property with eq | eq
    · exact Or.inr (by rw [eq])
    · exact Or.inl (by rw [eq, Prod.swap_swap])⟩

theorem reverse_inv : Function.Involutive (reverse (C := C)) := by
  rintro ⟨i, ⟨⟨x, y⟩, _⟩⟩
  rfl

variable (f : PairFamily G d L C U)

include f

theorem inside (a : Index C) : a.2.val.1 ⊆ U a.1 := by
  rw [← f.union]
  rcases a.2.property with eq | eq
  · rw [eq]
    exact subset_union_left
  · rw [eq]
    exact subset_union_right

theorem separate (a b : Index C) (ne : a ≠ b) : Disjoint a.2.val.1 b.2.val.1 := by
  by_cases same : a.1 = b.1
  · rcases a with ⟨i, ⟨p, hp⟩⟩
    rcases b with ⟨j, ⟨q, hq⟩⟩
    change i = j at same
    subst j
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (ne rfl).elim
    · apply (f.shape i).resolve_left
      intro one
      have fixed : (C i).swap = C i := Prod.ext one.symm one
      exact ne (by simp [fixed])
    · apply Disjoint.symm
      apply (f.shape i).resolve_left
      intro one
      have fixed : (C i).swap = C i := Prod.ext one.symm one
      exact ne (by simp [fixed])
    · exact (ne rfl).elim
  · exact (f.disjoint _ _ same).mono (f.inside a) (f.inside b)

def family : Parts (Index C) V where
  part a := a.2.val.1
  opposite := reverse
  inv := reverse_inv
  disjoint := f.separate

theorem side (a : Index C) : SideBound G d L (f.family.part a)
    (f.family.part (f.family.opposite a)) := by
  change SideBound G d L a.2.val.1 a.2.val.2
  rcases a.2.property with eq | eq
  · rw [eq]
    exact f.left _
  · rw [eq]
    exact f.right _

theorem bounds : f.family.Bounds G d L :=
  ⟨fun i => (f.side i).size, fun i => (f.side i).degree⟩

theorem exterior (x : V) : f.family.exterior x ↔ ∀ i, x ∉ U i := by
  constructor
  · intro out i mem
    rw [← f.union] at mem
    rcases mem_union.mp mem with left | right
    · exact out ⟨i, C i, Or.inl rfl⟩ left
    · exact out ⟨i, (C i).swap, Or.inr rfl⟩ right
  · exact fun away a hx => away a.1 (f.inside a hx)

end PairFamily

end

end TotalColoring.Host
