import MultiRows.Paired
import MultiRows.Budget

/-! Summing the boundary class estimate on a paired shore gives its
reserve load. The same estimate at one vertex gives the row bound. -/

namespace MultiTotal.Rows

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [Fintype J] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

theorem pair_rows (h : Entry.Reserved R.frame O k N j z) (labels : R.ExactLabels)
    (spec : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    {ξ t : ℝ} (dp : 0 < (d:ℝ)) (nn : 0 ≤ a₁ p z+5)
    (tc : ((N:ℝ)+2)*d*(a₁ p z+5) ≤ t)
    (lc : (k:ℝ)/d*(ξ*d)+(a₁ p z+5) ≤ 0.001*k)
    (i : C.K) (pair : C.pads.opposite i ≠ i)
    (sz : ((P.part i.val).card:ℝ) ≤ ((N:ℝ)+2)*d)
    (cap : ∀ x ∈ P.part i.val, ((G.star (G.keptEdges P) x).card:ℝ) ≤ ξ*d) :
    Split (expanded C G Q) (reserved C G Q O) ((P.part i.val).map (orig C G N d))
      (Grouping.weight (P := P) G (P.part i.val)) d k t ∧
    ∀ x ∈ (P.part i.val).map (orig C G N d),
      (((expanded C G Q).star (reserved C G Q O) x).card:ℝ) ≤ 0.001*k := by
  have point := paired_split R h labels spec i pair
  constructor
  · rw [Split,load,sum_map,Grouping.weight,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum point).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right sz nn).trans tc
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    have top := sub_le_iff_le_add.mp (abs_le.mp (point x hx)).2
    rw [add_comm] at top
    exact top.trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left (cap x hx) (div_nonneg (Nat.cast_nonneg k) dp.le)) _).trans lc)

end
end MultiTotal.Rows
