import MultiDistribution.Local
import MultiDistribution.Contra
import MultiDistribution.Short
import MultiDistribution.Coarse

/-! Lemma 14.4. The law for a factor satisfying the comparison
estimates in the fixed-multiplicity construction. -/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype C] [DecidableEq C] {G : Graph V E} {P : Layer G I}
  {Q : Copies P C} {Z : Cells Q} {R : Budget Q}

theorem lemma_14_4 (base : P.Base) (q : Q.Valid) (v : Z.Valid) (fits : R.Fits)
    (compare : Comparison Z R) : Nonempty P.Law := by
  apply q.law base
  intro m hm _ S obs
  obtain ⟨J,X,h⟩ := obs.locate base hm
  have region := h.region base fits compare
  have cheap := h.small fits
  have narrow := compare.narrow base q v fits J X region cheap
  have five := compare.five base q v fits J X region cheap narrow
  exact h.contradiction base q v fits compare (Z.changes_bound v base J X region cheap five)

end MultiTotal.Distribution.Layer
