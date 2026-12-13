import TotalColoring.FlowCoreBound

/-! Count all transfers by adding ordinary transfers and
the possible exceptional starts in the given color. -/

namespace TotalColoring.Flow

open Finset
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype C] {S : C → Finset V} {n : ℕ}
    (x : Index S → Pick V n) (X : Finset V) (c : C)

def terminals := univ.filter fun i => i.1 = c ∧ (x i).1 ∈ X

theorem mem_terminals (i : Index S) :
    i ∈ terminals x X c ↔ i.1 = c ∧ (x i).1 ∈ X := by simp [terminals]

theorem terminals_le (D : C → Finset V)
    (direct : ∀ i, (x i).2 = none → (x i).1 ∈ X → i.2.val ∈ D i.1) :
    (terminals x X c).card ≤ (coreColor x X c).card + (D c).card := by
  let E := (terminals x X c).filter fun i => (x i).2 = none
  have sub : terminals x X c ⊆ coreColor x X c ∪ E := by
    intro i hi
    by_cases h : (x i).2 = none
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, h⟩)
    obtain ⟨col, hit⟩ := (mem_terminals x X c i).mp hi
    exact mem_union_left _ ((mem_coreColor _ _ _ _).mpr ⟨col, Option.isSome_iff_ne_none.mpr h,
      hit⟩)
  refine le_trans ((card_le_card sub).trans (card_union_le _ _)) (add_le_add le_rfl ?_)
  refine card_le_card_of_injOn (fun i : Index S => i.2.val) ?_ ?_
  · intro i hi
    obtain ⟨h, none⟩ := mem_filter.mp hi
    obtain ⟨col, hit⟩ := (mem_terminals x X c i).mp h
    rw [← col]
    exact direct i none hit
  · rintro ⟨a, y⟩ hy ⟨b, z⟩ hz same
    have ac : a = c := ((mem_terminals x X c _).mp (mem_filter.mp hy).1).1
    have bc : b = c := ((mem_terminals x X c _).mp (mem_filter.mp hz).1).1
    subst a b
    exact congrArg (Sigma.mk c) (Subtype.ext same)

end
end TotalColoring.Flow
