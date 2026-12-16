import MultiInc.Choose

/-! No edge name incident to an exterior vertex is discarded. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V)

theorem kept_edgeTo {x : V} (hx : P.exterior x) (S : Finset V) :
    (G.spanning (G.keptEdges P)).edgeTo S x = G.edgeTo S x := by
  rw [edgeTo_star,edgeTo_star,← G.kept_exterior P hx]
  congr 1
  apply card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨star,other⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨G.mem_star.mpr ⟨e.property,((G.spanning (G.keptEdges P)).mem_star.mp star).2⟩,other⟩
  · intro _ _ _ _ eq
    exact Subtype.ext eq
  · intro e he
    obtain ⟨star,other⟩ := mem_filter.mp he
    have both := G.mem_star.mp star
    exact ⟨⟨e,both.1⟩,mem_filter.mpr ⟨(G.spanning (G.keptEdges P)).mem_star.mpr ⟨mem_univ _,both.2⟩,other⟩,rfl⟩

theorem kept_le {d : ℕ} (reg : ∀ x, G.deg x = d) (x : V) :
    (G.spanning (G.keptEdges P)).deg x ≤ d := by
  rw [spanning_deg,← reg x]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

end
end MultiTotal.Stage
