import MultiResidual.Virtual
import MultiResidual.TraceLive
import MultiRegions.Virtual

/-! At any live vertex of an ordinary padding graph, at least nine
tenths of the initial degree is virtual. The same reserve split and
the two actual switch losses leave at least four fifths of k. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "H" => Support.graph (C.support G Q reg) B
local notation "T" => vertices C G N d
local notation "M" => expanded C G Q

theorem virtual_names (virt : R.W = G.virt C.pads Q) :
    reserved C G Q R.frame.virtual = Regions.virtualNames C G Q := by
  have eq (e : ↥(G.activePad P C.K C.opp Q)) :
      e ∈ R.frame.virtual ↔ e.val ∈ G.virt C.pads Q := by
    change e ∈ Padding.virtual (G.activePad P C.K C.opp Q) R.W ↔ _
    rw [virt]
    simp only [Padding.virtual,mem_filter,mem_univ,true_and]
  ext e
  rw [Regions.mem_virtual,reserved,selected]
  simp only [eq]

variable (h : Entry.Reserved R.frame O k N j z)
    (virt : R.W = G.virt C.pads Q)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (regularity : ∀ v, G.deg v = d) (bounds : G.PadBounds P N d) (large : 10 ≤ d)

include h virt pads regularity bounds large

set_option maxHeartbeats 1400000 in
theorem virtual_initial (x : ↥T) (hx : x ∈ Regions.ordinary C G N d) :
    0.9*(k:ℝ) - (a₁ p z+5) ≤
      (((H).star (O ∩ R.frame.virtual) (B.project x.val)).card:ℝ) := by
  obtain ⟨vis,inside⟩ := (Regions.mem_ordinary C G x).mp hx
  have pad : B.project x.val ∈ R.frame.pad := by
    obtain ⟨i,u,eq⟩ := (inner_univ_iff _ _).mp inside
    rw [← eq]
    exact Prepare.padMap_mem B N i u
  have split := (abs_le.mp (Residual.virtual_split R h _ pad)).1
  have lower := Regions.padding_of_bounds C G Q pads reg large regularity bounds x hx
  rw [← virtual_names R virt,Rows.star_live B Q reg R.frame.virtual pads x vis] at lower
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have pay := mul_le_mul_of_nonneg_left lower (div_nonneg (Nat.cast_nonneg k) dp.le)
  rw [mul_left_comm,div_mul_cancel₀ _ dp.ne'] at pay
  linarith only [split,pay]

variable [DecidableEq E] {r : ℕ}
    {Y₁ Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}

set_option maxHeartbeats 1800000 in
theorem virtual_survival (cost : 4*(d:ℝ)^((7:ℝ)/8) + (a₁ p z+5) ≤ z*d/2)
    (x : ↥T) (hx : x ∈ Regions.ordinary C G N d)
    (used : (((M).star (reserved C G Q O ∩ (univ.biUnion Y₁ ∪ univ.biUnion Y₂))
      x).card:ℝ) ≤ 2*(d:ℝ)^((7:ℝ)/8)) :
    0.8*(k:ℝ) ≤ (((M).star
      (reserved C G Q (O ∩ R.frame.virtual) ∩ Residual.left C G Q Y₂) x).card:ℝ) := by
  have lo := virtual_initial R h virt pads regularity bounds large x hx
  have pay := Residual.trace_live_sub B Q reg O pads
    (U := O ∩ R.frame.virtual) inter_subset_left x ((Regions.mem_ordinary C G x).mp hx).1 used
  have one : 1 ≤ (d:ℝ)^((7:ℝ)/8) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  have near : |(k:ℝ)-5*z*d| ≤ 1 := h.near
  linarith only [lo,pay,cost,one,(abs_le.mp near).1]

end
end MultiTotal.Contacts
