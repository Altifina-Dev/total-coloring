import MultiGroup.Names
import MultiRows.Geometry
import MultiRows.Paired
import MultiResidual.Grouped

/-! The signed load uses the actual remaining names. On either shore
of a paired core, grouped or ungrouped, the original kept degree
equals the full active degree after the padding is removed. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical MultiTotal.Group Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)
    (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

local notation "H" => expanded C G Q
local notation "D" => reserved C G Q univ
local notation "v" => orig C G N d
local notation "L" => Physical.A C G N d
local notation "R" => Physical.B C G N d

include B reg pads

theorem part_incidences (j : I) (pair : P.opposite j ≠ j) :
    (incidences (H) (D) ((P.part j).map v):ℝ) = Grouping.weight (P := P) G (P.part j) := by
  rw [incidences,sum_map,Nat.cast_sum,Grouping.weight]
  refine sum_congr rfl fun x hx => congrArg (Nat.cast : ℕ → ℝ) ?_
  by_cases mem : j ∈ C.K
  · exact Rows.paired_degree B Q reg pads ⟨j,mem⟩
      (fun eq => pair (congrArg Subtype.val eq)) x hx
  have eq : Accounting.actualNames C G Q univ = G.keptEdges P := by
    ext e
    rw [Accounting.mem_actualNames]
    exact ⟨fun h => h.choose,fun he => ⟨he,mem_univ _⟩⟩
  rw [← Residual.grouped_actual C G Q univ j mem x hx,eq]

variable (regular : ∀ x, G.deg x = d)

include regular

theorem signed_total (i : Core C) (hr : (R i).Nonempty) :
    (incidences (H) (D) (L i):ℝ) - incidences (H) (D) (R i) =
      (d:ℝ)*(((L i).card:ℝ)-(R i).card) := by
  have ne : P.opposite ((mixed C).head i) ≠ (mixed C).head i := by
    intro eq
    simp [Physical.B,rhs_eq,Grouping.R,eq] at hr
  have other : P.opposite (P.opposite ((mixed C).head i)) ≠ P.opposite ((mixed C).head i) := by
    rw [P.inv]
    exact Ne.symm ne
  refine Eq.trans ?_ (Rows.signed C G regular i hr)
  rw [Physical.A,Physical.B,lhs_eq,rhs_eq,Grouping.L,Grouping.R,ite_eq_right ne,
    part_incidences B Q reg pads _ ne,part_incidences B Q reg pads _ other]

end
end MultiTotal.Contacts
