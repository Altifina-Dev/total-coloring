import TotalColoring.TightAssembly

/-! Separate the tight and large indices for the last two vertex
stages. This does not change which core any index represents. -/

namespace TotalColoring.Extraction

open Finset
open scoped Classical
noncomputable section

variable {V : Type} (A P : Finset (Finset V)) (parts : Finset V → Finset (Finset V))

abbrev TightIndex := {W : ↥P // parts W.val ≠ ∅}
abbrev LargeIndex := {W : ↥P // parts W.val = ∅}

def mergeIndex : ↥A ⊕ TightIndex P parts ⊕ LargeIndex P parts → ↥A ⊕ ↥P
  | .inl S => .inl S
  | .inr (.inl W) => .inr W.val
  | .inr (.inr W) => .inr W.val

theorem merge_injective : Function.Injective (mergeIndex A P parts) := by
  rintro (s|a|b) (t|c|d) eq <;> simp only [mergeIndex, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq] at eq ⊢ <;> try contradiction
  · exact eq
  · exact Subtype.ext eq
  · exact a.property (eq.symm ▸ d.property)
  · exact c.property (eq ▸ b.property)
  · exact Subtype.ext eq

theorem merge_surjective : Function.Surjective (mergeIndex A P parts) := by
  rintro (s|W)
  · exact ⟨.inl s,rfl⟩
  by_cases empty : parts W.val = ∅
  · exact ⟨.inr (.inr ⟨W,empty⟩),rfl⟩
  exact ⟨.inr (.inl ⟨W,empty⟩),rfl⟩

end
end TotalColoring.Extraction
