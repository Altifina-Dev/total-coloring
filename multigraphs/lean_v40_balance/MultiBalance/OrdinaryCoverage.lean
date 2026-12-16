import MultiBalance.OrdinaryIncidence
import MultiMain.TallyEquation

/-!
## Comparing coverage with boundary incidences

On the original vertices of a part, a boundary incidence certifies
coverage. If only nonvirtual names can meet the part, all coverage
comes from these incidences.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    [DecidableRel J.Adj] {Z : Finset (↥C ⊕ J.edgeSet)}

local notation "H" => onHost G P Q C J

variable (A : ((onHost G P Q C J).spanning Z).Painting (Fin r))

theorem paintClass_boundary_le (i : I) (j : Fin r) :
    boundaryCount G P Q C J (paintClass A) i j ≤
      A.coverage ((P.part i).map Function.Embedding.inl) j :=
  paintClass_sub_le (G := H) (Z := Z) A j (baseNames G P Q C J) (P.part i)
    Function.Embedding.inl

theorem paintClass_boundary_eq (i : I) (j : Fin r)
    (old : ∀ x ∈ P.part i, ∀ e ∈ Z, (H).Inc (.inl x) e → e ∈ baseNames G P Q C J) :
    boundaryCount G P Q C J (paintClass A) i j =
      A.coverage ((P.part i).map Function.Embedding.inl) j :=
  paintClass_sub_eq (G := H) (Z := Z) A j (baseNames G P Q C J) (P.part i)
    Function.Embedding.inl old

end
end MultiTotal.Stage
