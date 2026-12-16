import MultiContacts.Discard
import MultiContacts.Choice

/-! A padding region that is kept is disjoint from every
selected core. A part of this region would force the entire
ordinary part to have been selected. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J K : Type} {P : Parts I V} [Fintype V] [Fintype E] [DecidableEq V]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ}

local notation "v" => orig C G N d

theorem pad_apart (W : K → Finset ↥(vertices C G N d)) (a : C.K)
    (fixed : C.pads.opposite a = a) (kept : ¬ Dropped C G W a)
    (l : K) (i : I) (atPart : W l = (P.part i ∪ P.part (P.opposite i)).map v) :
    Disjoint (padRegion C G N d a) (W l) := by
  refine disjoint_left.mpr fun x hx hy => kept ⟨fixed,l,?_⟩
  rw [atPart] at hy ⊢
  obtain ⟨y,hit,rfl⟩ := mem_map.mp hy
  have inside := (orig_padRegion C G a y).mp hx
  have fix : P.opposite a.val = a.val := congrArg Subtype.val fixed
  have eq : i = a.val := by
    rcases mem_union.mp hit with hl | hr
    · exact P.unique hl inside
    · exact P.inv.injective ((P.unique hr inside).trans fix.symm)
  rw [eq,fix,union_idempotent]

end
end MultiTotal.Contacts
