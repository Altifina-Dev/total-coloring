import MultiCopies.Counts

/-! No copied name joins different outer copies. In particular,
a vertex in a second copy contributes no group or entry counts. -/

namespace MultiTotal.Layers

open Finset Division
open scoped Classical
noncomputable section

variable {V E K F J : Type} {G : Graph V E} {p : ℕ} [Fintype K]
    (P : Plan G J p) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool) (A : Finset E)
    {k l : K} (ne : k ≠ l) (x : V) (i : J)

local notation "Q" => (plan P H real lab)

include ne

theorem group_other :
    (Q).count (copies K F A) (.group (k,x) (l,i)) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  rintro (⟨m,e⟩ | f) he
  · have h := (mem_filter.mp he).2
    simp only [cellMatch,CellTest.forward,graph_a_inl,graph_b_inl,
      Prod.mk.injEq,plan_cell_some] at h
    rcases h.2 with ⟨⟨a,_⟩,_,_,_,b,_⟩ | ⟨⟨a,_⟩,_,_,_,b,_⟩ <;> exact ne (a.symm.trans b)
  · exact inr_notMem_copies K A f (mem_filter.mp he).1

theorem into_other :
    (Q).count (copies K F A) (.into (k,x) (l,i)) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  rintro (⟨m,e⟩ | f) he
  · have h := (mem_filter.mp he).2
    simp only [cellMatch,CellTest.forward,graph_a_inl,graph_b_inl,
      Prod.mk.injEq,plan_cell_some] at h
    rcases h.2 with ⟨⟨a,_⟩,_,b,_⟩ | ⟨⟨a,_⟩,_,b,_⟩ <;> exact ne (a.symm.trans b)
  · exact inr_notMem_copies K A f (mem_filter.mp he).1

end
end MultiTotal.Layers
