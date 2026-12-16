import MultiCopies.Vertical
import MultiRestore.Room

/-! Every name is either issued or still available. Initially all
vertical names are available. At each subsequent copy all new vertical
names are issued, along with the slots taken during the stage. -/

namespace MultiTotal.Transition

open Finset Division Layers

theorem begin_full (K E F : Type) [Fintype K] [Fintype E] [Fintype F]
    [DecidableEq ((K × E) ⊕ F)] :
    univ ⊆ copies K F (univ : Finset E) ∪ vertical E univ := by
  rintro (⟨k,e⟩ | f) _
  · exact mem_union_left _ ((inl_mem_copies F univ k e).mpr (mem_univ _))
  · exact mem_union_right _ ((inr_mem_vertical E K univ f).mpr (mem_univ _))

variable {V E : Type} [Fintype E] [DecidableEq E]

theorem next_full (K F : Type) [Fintype K] [Fintype F] [DecidableEq ((K × E) ⊕ F)]
    {O S : Finset E} (X : Finset E) (full : univ ⊆ O ∪ S) :
    univ ⊆ active K (O ∪ X) (univ : Finset F) ∪ copies K F (S \ X) := by
  rintro (⟨k,e⟩ | f) _
  · by_cases hx : e ∈ X
    · exact mem_union_left _ ((inl_mem_active _ _ k e).mpr (mem_union_right _ hx))
    rcases mem_union.mp (full (mem_univ e)) with ho | hs
    · exact mem_union_left _ ((inl_mem_active _ _ k e).mpr (mem_union_left _ ho))
    · exact mem_union_right _ ((inl_mem_copies _ _ k e).mpr (mem_sdiff.mpr ⟨hs,hx⟩))
  · exact mem_union_left _ ((inr_mem_active _ _ _ f).mpr (mem_univ _))

variable [Fintype V] [DecidableEq V] {J C : Type} {G : Graph V E} {p : ℕ}
    {P : Plan G J p} {T : Frame P C} {A : Finset E} {g j : ℕ} {b η e : ℝ}

theorem current_bound (tr : T.Track A g j b e) (gr : T.Ground j b η)
    (tol : e ≤ T.ε) (gp : 0 < g) (x : V) : (G.star A x).card ≤ g := by
  by_cases hx : x ∈ P.X ∪ P.W
  · exact (tr.regular x (mem_union.mp hx)).le
  · have bound := Restore.rep A (Subset.refl A) tr gr tol gp x hx
    rw [inter_self] at bound
    exact Nat.cast_le (α := ℝ) |>.mp (bound.trans
      (mul_le_of_le_one_left (Nat.cast_nonneg g) (by norm_num : (0.005:ℝ) ≤ 1)))

end MultiTotal.Transition
