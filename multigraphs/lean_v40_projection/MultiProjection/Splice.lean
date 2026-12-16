import MultiIteration.Auxiliary

/-! Concatenation of a full batch and the remaining matchings.
Both the original edges and the private pairs use this indexing. -/

namespace MultiTotal.Projection

open Finset
noncomputable section

variable {q t : ℕ} (ht : q ≤ t) {X Y : Type}

def joinIndex (h : q ≤ t) : (Fin q ⊕ Fin (t-q)) ≃ Fin t :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

def splice (h : q ≤ t) (f : Fin q → X) (g : Fin (t-q) → X) (i : Fin t) :=
  Sum.elim f g ((joinIndex h).symm i)

@[simp] theorem splice_left (f : Fin q → X) (g : Fin (t-q) → X) (i : Fin q) :
    splice ht f g (joinIndex ht (.inl i)) = f i := by simp [splice]

@[simp] theorem splice_right (f : Fin q → X) (g : Fin (t-q) → X) (i : Fin (t-q)) :
    splice ht f g (joinIndex ht (.inr i)) = g i := by simp [splice]

theorem splice_all (f : Fin q → X) (g : Fin (t-q) → X)
    (u : Fin q → Y) (v : Fin (t-q) → Y)
    {P : X → Y → Prop} (h : ∀ i, P (f i) (u i)) (k : ∀ i, P (g i) (v i))
    (i : Fin t) : P (splice ht f g i) (splice ht u v i) := by
  obtain ⟨i | i,rfl⟩ := (joinIndex ht).surjective i
  · rw [splice_left,splice_left]; exact h i
  · rw [splice_right,splice_right]; exact k i

theorem splice_dis {f : Fin q → Finset X} {g : Fin (t-q) → Finset X}
    (h : Pairwise fun i j => Disjoint (f i) (f j))
    (k : Pairwise fun i j => Disjoint (g i) (g j))
    (sep : ∀ i j, Disjoint (f i) (g j)) :
    Pairwise fun i j => Disjoint (splice ht f g i) (splice ht f g j) := by
  intro i j
  obtain ⟨i | i,rfl⟩ := (joinIndex ht).surjective i <;>
    obtain ⟨j | j,rfl⟩ := (joinIndex ht).surjective j <;> intro ne
  · rw [splice_left,splice_left]
    exact h (fun eq => ne (by rw [eq]))
  · rw [splice_left,splice_right]
    exact sep i j
  · rw [splice_right,splice_left]
    exact (sep j i).symm
  · rw [splice_right,splice_right]
    exact k (fun eq => ne (by rw [eq]))

theorem splice_sum (f : Fin q → X) (g : Fin (t-q) → X)
    (u : Fin q → Y) (v : Fin (t-q) → Y) (w : X → Y → ℝ) :
    (∑ i, w (splice ht f g i) (splice ht u v i)) =
      (∑ i, w (f i) (u i)) + ∑ i, w (g i) (v i) := by
  rw [← Equiv.sum_comp (joinIndex ht),Fintype.sum_sum_type]
  simp only [splice_left,splice_right]

end
end MultiTotal.Projection
