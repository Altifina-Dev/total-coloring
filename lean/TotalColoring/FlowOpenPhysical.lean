import TotalColoring.FlowGhost
import TotalColoring.PhysicalHost
import TotalColoring.KempeRestrict

/-! After auxiliary edges are discarded every remaining edge at an
original vertex of a paired part is physical. Restriction therefore
preserves both counts in each paired discrepancy. -/

namespace TotalColoring.Host.Parts

open Finset
open scoped Classical
noncomputable section

variable {V I C : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d : ℕ} (R : P.Rows G L d)

theorem physical_paired (i : I) (hi : P.opposite i ≠ i)
    (x : P.Vertex G L d) (hx : x ∈ P.originalPart G L d i)
    (y : P.Vertex G L d) (edge : (P.activeGraph G R).Adj x y) :
    (P.physical G L d).Adj x y := by
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
  have long : Sum.inl v ∈ P.longSet G L d i :=
    (P.mem_longSet G i _).mpr ⟨.inl ⟨v,hv⟩,rfl⟩
  have base := P.outside_base G R (P.host G R) (fun _ _ h => .inl h) i _ long y
    edge.1 (fun short => edge.2.2 (P.aux_short G i hi y short))
  rcases y with y | z
  · exact (SimpleGraph.map_adj_apply (f := (.inl : V ↪ P.Vertex G L d))).mpr base
  · exact False.elim base

theorem restrict_discrepancy (next : Oriented.System.Classes (P.activeGraph G R) C)
    (i : I) (hi : P.opposite i ≠ i) (c : C) :
    let U := P.originalPart G L d i
    let W := P.originalPart G L d (P.opposite i)
    (next.restrict (P.physical G L d)).discrepancy U W c = next.discrepancy U W c := by
  intro U W
  have other : P.opposite (P.opposite i) ≠ P.opposite i := by
    rw [P.inv]
    exact Ne.symm hi
  rw [Oriented.System.Classes.discrepancy, Oriented.System.Classes.discrepancy,
    next.restrict_count _ U (P.physical_paired G R i hi),
    next.restrict_count _ W (P.physical_paired G R _ other)]

end
end TotalColoring.Host.Parts
