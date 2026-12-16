import MultiRows.Charges
import MultiPhysical.Start
import MultiPhysical.Inside

/-! Every name at a grouped representative survives expansion.
Summing on a shore therefore gives the reserved load from the
compressed host. At one original vertex, the full active degree
already bounds its reserved degree. -/

namespace MultiTotal.Rows

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N k : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)
    (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    (O : Finset ↥(G.activePad P C.K C.opp Q))

local notation "A" => expanded C G Q
local notation "R" => reserved C G Q O
local notation "v" => orig C G N d

theorem group_sum (i : J) (w : Bool) :
    (∑ x ∈ (if w then C.L i else C.R i).map v, (((A).star R x).card:ℝ)) =
      ∑ x ∈ B.shore (C.Aux G N d) i w, ((((C.support G Q reg).graph B).star O x).card:ℝ) := by
  refine select_sum G (activeGraph C G Q) (vertices C G N d) v
    ((C.support G Q reg).graph B) B.project (fun _ => rfl) (fun _ => rfl) O _ _ ?_
    (group_stays B Q i w)
  cases w
  · exact group_right B N i
  · exact group_left B N i

section
variable [DecidableEq (G.padHost C.pads Q).EdgeType]

include reg in
theorem group_star
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (i : J) (x : V) (hx : x ∈ C.body i) :
    (((A).star R (v x)).card:ℝ) ≤ 2*(θ*d) := by
  obtain ⟨j,hj,hx'⟩ := C.index hx
  have le := select_bound G (activeGraph C G Q) (vertices C G N d) v O (v x)
  have degree : (activeGraph C G Q).deg (v x).val = (G.star (G.keptEdges P) x).card :=
    ((G.padHost C.pads Q).spanning_deg _ (.inl x)).trans ((C.support G Q reg).load i x hx)
  exact (Nat.cast_le.mpr (le.trans degree.le)).trans (cap j hj x hx')

include reg in
theorem group_row
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (i : J) (w : Bool) (x : ↥(vertices C G N d))
    (hx : x ∈ (if w then C.L i else C.R i).map v) :
    (((A).star R x).card:ℝ) ≤ 2*(θ*d) := by
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  apply group_star Q reg O cap i y
  cases w
  · exact mem_union_right _ hy
  · exact mem_union_left _ hy

end

variable {B Q reg O}
    (h : Accounting.ReservedTotals B (C.support G Q reg) O k)

include h

theorem group_shore (i : J) (w : Bool) :
    |(∑ x ∈ (if w then C.L i else C.R i).map v, (((A).star R x).card:ℝ)) -
      (k:ℝ)*(Grouping.weight (P := P) G (if w then C.L i else C.R i)/(d:ℝ)^2)*d| ≤
      d*(Real.log d)^3 := by
  rw [group_sum B Q reg O i w]
  exact h.shore i w

theorem group_signed (i : J) (hr : (C.R i).Nonempty) :
    |(∑ x ∈ (C.L i).map v, (((A).star R x).card:ℝ)) -
      (∑ x ∈ (C.R i).map v, (((A).star R x).card:ℝ)) -
      (k:ℝ)*(((C.L i).card:ℝ) - (C.R i).card)| ≤ d*(Real.log d)^3 := by
  have left := group_sum B Q reg O i true
  have right := group_sum B Q reg O i false
  simp only [↓reduceIte,Bool.false_eq_true] at left right
  rw [left,right]
  exact h.signed i hr

end
end MultiTotal.Rows
