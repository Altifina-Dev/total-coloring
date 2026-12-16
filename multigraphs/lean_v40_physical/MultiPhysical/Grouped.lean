import MultiPhysical.Group
import MultiPhysical.Sizes
import MultiExpand.Cores

/-! Apply the grouped estimates from the actual matching union.
The signed total uses the original shore sizes, since the two
representative counts have exactly the same difference. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs Restriction Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p t : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

variable [Fintype J] {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    {O : Finset ↥(G.activePad P C.K C.opp Q)}
    {γ b η ε u l a L : ℝ}

local notation "S" => live C G N d
local notation "f" => (fun x : ↥(vertices C G N d) => B.project (Subtype.val x))
local notation "H" => Support.graph (C.support G Q reg) B
local notation "K" => ground C G Q
local notation "T" => vertices C G N d


variable {M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin t → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}
    {X : Finset (Finset (B.Point (C.Aux G N d)))}
    (h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      X R.neighborhoods O N γ η b M D F)

local notation "Y" => coloring h.family (K)

private theorem same_misses {V E : Type} {d₁ d₂ : DecidableEq V} {t : ℕ}
    {G : Graph V E} {M : Fin t → Finset E} {D F : Fin t → Finset (V × V)} {X : Finset V} :
    @Restriction.misses V E d₁ t G M D F X = @Restriction.misses V E d₂ t G M D F X := by
  rw [Subsingleton.elim d₁ d₂]

variable (g : Accounting.Grouped B (C.support G Q reg) M D F b)
    (limit : ∀ i w, ((B.shore (C.Aux G N d) i w).card:ℝ) ≤ b*d)

local notation "shore" => B.shore (C.Aux G N d)

include g limit

set_option maxHeartbeats 1500000 in
theorem single (i : J) (fixed : P.opposite (C.head i) = C.head i) :
    Expand.Ordinary (unionGraph h.family (K)) f (surviving M D (K)) (Y)
      (A C G N d (.inl i)) b d := by
  refine ⟨shore i true,group_left B N i,?_,ordinary_private R h i fixed,?_,limit i true⟩
  · rw [A,card_map]
    exact shore_parity B _ i fixed
  · rw [A,card_map,group_free R h]
    exact same_misses.trans_le (g.single i fixed).2

set_option maxHeartbeats 2600000 in
theorem paired {P₀ : PairedParts (B.Point (C.Aux G N d))}
    (pair : Pairs B (C.Aux G N d) P₀) (i : J) (ne : P.opposite (C.head i) ≠ C.head i) :
    Expand.Bipartite (unionGraph h.family (K)) f (surviving M D (K)) (Y) P₀
      (A C G N d (.inl i)) (Physical.B C G N d (.inl i)) true γ η b d := by
  obtain ⟨hr,miss,_,sign⟩ := g.paired i ne
  obtain ⟨mem,mate⟩ := pair.grouped i ne true
  have off := shore_offset B _ i hr
  refine ⟨shore i true,shore i false,group_left B N i,group_right B N i,?_,
    mem,mate,paired_private R h g i ne,shore_sep B _ i,?_⟩
  · rw [A,Physical.B,card_map,card_map]
    exact off
  simp only [ite_true]
  refine ⟨?_,?_,limit i true,limit i false⟩
  · refine signed_bound h.family (K) _ _ off ?_ ?_
    · intro x hx
      rcases mem_union.mp hx with l | r
      · exact group_stays B Q i true x l
      · exact group_stays B Q i false x r
    · simpa only [Grouping.L,Grouping.R,ite_eq_right ne] using sign
  · rw [group_free R h,group_free R h,width,A,Physical.B,card_map,card_map]
    change _ ≤ 2.9 * max ((C.L i).card:ℝ) (C.R i).card
    rw [Grouping.R,ite_eq_right ne]
    exact (congrArg₂ (· + ·) same_misses same_misses).trans_le miss

end
end MultiTotal.Physical
