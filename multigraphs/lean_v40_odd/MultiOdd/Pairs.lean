import MultiOdd.Bundle

/-!
For disjoint left and right sides, the two orientations of crossing
bundles contribute disjoint sets of edge names.
-/

namespace MultiTotal.Odd

open Finset Graph
open scoped Classical
noncomputable section

variable {V E C D : Type} [Fintype E] [Fintype C] [Fintype D]
    (H : Graph V E) (f : C ↪ V) (g : D ↪ V) (U : Finset V)

def pairedCrossing : Finset E := crossing H f g U ∪ crossing H g f U

theorem pairedCrossing_subset : pairedCrossing H f g U ⊆ H.boundary U :=
  union_subset (crossing_subset H f g U) (crossing_subset H g f U)

theorem crossing_disjoint (sep : ∀ i j, f i ≠ g j) :
    Disjoint (crossing H f g U) (crossing H g f U) := by
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨i,j,hi,_,b⟩ := (mem_crossing H f g U).mp he
  obtain ⟨j',i',_,hi',b'⟩ := (mem_crossing H g f U).mp he'
  exact sep i j' (crossing_unique H U hi hi' b b').1

theorem paired_count {t : ℕ} (sep : ∀ i j, f i ≠ g j)
    (h : ∀ i j, t ≤ (H.bundle (f i) (g j)).card) :
    t * ((present f U).card * (Fintype.card D - (present g U).card) +
      (present g U).card * (Fintype.card C - (present f U).card)) ≤
      (pairedCrossing H f g U).card := by
  rw [pairedCrossing,card_union_of_disjoint (crossing_disjoint H f g U sep),Nat.mul_add]
  refine Nat.add_le_add (crossing_count H f g U (fun i j _ _ => h i j))
    (crossing_count H g f U ?_)
  intro j i _ _
  have eq : H.bundle (g j) (f i) = H.bundle (f i) (g j) := by
    ext e
    rw [bundle,bundle,mem_filter,mem_filter]
    grind
  rw [eq]
  exact h i j

end
end MultiTotal.Odd
