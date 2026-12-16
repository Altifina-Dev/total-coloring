import MultiPhysical.GroupPart
import MultiPhysical.Padding
import MultiPhysical.Small
import MultiInputs.PadSize

/-! Ungrouped parts count boundary names on original vertices. For
the per-color estimate on an ordinary part, enlarge the test to the
entire long shore and include the port matching. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs
open scoped Classical
noncomputable section

private theorem mask_mono {V E : Type} {t : ℕ} (M : Fin t → Finset E)
    (D F : Fin t → Finset (V × V)) {U W : Finset E} (sub : U ⊆ W) :
    mask M D F U ⊆ mask M D F W := by
  intro e he
  obtain ⟨c,a,rfl,mem⟩ := (mem_mask M D F U).mp he
  exact (mem_mask M D F W).mpr ⟨c,a,rfl,sub mem⟩

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p t : ℕ} {θ δ η b : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

theorem original_left (B : Packing C G μ d θ) (N : ℕ) [DecidableEq (B.Point (C.Aux G N d))]
    (i : C.K) : original B (C.Aux G N d) i.val ⊆ left B N i := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_map.mpr ⟨.inl (.inl ⟨y,hy⟩),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem projected_original (B : Packing C G μ d θ) (N : ℕ)
    [DecidableEq (B.Point (C.Aux G N d))] (i : C.K) (x : ↥(vertices C G N d)) :
    x ∈ (P.part i.val).map (orig C G N d) ↔ B.project x.val ∈ original B (C.Aux G N d) i.val := by
  rw [mem_original B _ i]
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,eq⟩
    exact mem_map.mpr ⟨y,hy,Subtype.ext eq.symm⟩

variable [Fintype J] {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p)
    {X : Finset (Finset (B.Point (C.Aux G N d)))} {O : Finset ↥(G.activePad P C.K C.opp Q)}
    {M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin t → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}
    (h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      X R.neighborhoods O N δ η b M D F)

local notation "K" => ground C G Q
local notation "T" => vertices C G N d
local notation "H" => activeGraph C G Q
local notation "L" => original B (C.Aux G N d)
local notation "Y" => coloring h.family K
local notation "names" => mask (cut M K) D (emptyPairs _ t)

set_option maxHeartbeats 1500000 in
theorem ungrouped_total (boundary : Accounting.Boundary C G Q M δ η) (i : C.K) :
    |(∑ c, (GroupBalance.count Y (L i.val) (names (base C G Q)) c : ℝ)) -
      (t:ℝ)*Inputs.weight C G d i*d| ≤ (2300+8200/δ)*d := by
  rw [total_mask,← boundary_hits B Q reg M i]
  exact boundary.total i

set_option maxHeartbeats 2000000 in
theorem ungrouped_part (i : C.K)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (virt : R.W = G.virt C.pads Q) (bounds : G.PadBounds P N d)
    (ready : Ready N d) (regularity : ∀ x, G.deg x = d)
    (boundary : Accounting.Boundary C G Q M δ η)
    (P₀ : PairedParts (B.Point (C.Aux G N d))) (pair : Pairs B (C.Aux G N d) P₀) :
    PartCount (fun x : ↥T => B.project x.val) (surviving M D K)
      (embed H T E h.family) Y P₀ (sides B N) d δ
      ((P.part i.val).map (orig C G N d)) (reserved C G Q (base C G Q))
      (if C.pads.opposite i = i then .ordinary else .paired) (Inputs.weight C G d i) := by
  refine ⟨L i.val,names (base C G Q),projected_original B N i,
    mask_sub _ _ _ _,mask_iff R h (base C G Q),fun _ => ungrouped_total R h boundary i,?_⟩
  by_cases fixed : C.pads.opposite i = i
  · rw [ite_eq_left fixed]
    refine ⟨right B N i,right_mem B N i fixed,left B N i,names (nonvirt C G Q),
      original_left B N i,mask_mono _ _ _ (original_nonvirt C G Q),
      padding_across R h pads virt i,Inputs.sep B N i i,padding_short R h virt i,?_⟩
    rw [add_assoc,add_comm]
    exact sub_le_iff_le_add.mp (Inputs.offset B N ready bounds regularity i)
  · rw [ite_eq_right fixed]
    exact ⟨(pair.ungrouped i (fun eq => fixed (Subtype.ext eq))).1,
      coverage_le R h ready.pos pads i fixed⟩

end
end MultiTotal.Physical
