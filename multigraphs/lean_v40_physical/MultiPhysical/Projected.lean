import MultiPhysical.Start

/-! Initial free counts on the projected live set, including the
prescribed tests of Proposition 14.3. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs Restriction Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p t : ℕ} {θ : ℝ} {C : Grouping P J}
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
local notation "R₀" => reserved C G Q O
local notation "G₀" => expanded C G Q

omit [DecidableEq E] in
theorem live_regular : (S).image f ⊆ R.regularSet := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact (R.regular_iff _).mpr (regular B N v hv)

variable {M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin t → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}
    {X : Finset (Finset (B.Point (C.Aux G N d)))}
    (h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      X R.neighborhoods O N γ η b M D F)

local notation "Y" => coloring h.family (K)

include pads
omit [DecidableEq E] in
theorem live_count (x) (hx : x ∈ (S).image f) :
    ((Y).freeCount x : ℝ) = misses (H) M D F {x} :=
  same_free h.family (K) x (projected_stays B Q pads x hx) (live_away B x hx)

omit [DecidableEq E] in
theorem live_sum (U) (sub : U ⊆ (S).image f) :
    (∑ x ∈ U, ((Y).freeCount x : ℝ)) = misses (H) M D F U := by
  rw [← misses_sum]
  exact sum_congr rfl fun x hx => live_count R pads h x (sub hx)

omit [DecidableEq E] in
theorem side_count (U) (mem : U ∈ sides B N) :
    (∑ x ∈ U, ((Y).freeCount x : ℝ)) ≤ (1100+4100/γ)*d := by
  rw [live_sum R pads h U (sides_sub B N U mem)]
  obtain ⟨i,_,rfl | rfl⟩ := (mem_sides B N U).mp mem
  · exact h.left i
  · exact h.right i

omit [DecidableEq E] in
theorem few_count (x) (mem : x ∈ S) :
    ((Y).freeCount (f x) : ℝ) ≤ Stage.allowance d := by
  have v := mem_image_of_mem f mem
  rw [live_count R pads h _ v]
  apply h.one
  simpa only [Setup.regularSet,mem_union] using live_regular R v

omit [DecidableEq E] in
theorem rare_count {I₀ : Type} [Fintype I₀] (e : ↥T → Option I₀)
    (chosen : tests S f e ⊆ X)
    (bound : ∀ i, (((S).filter fun x => e x = some i).card:ℝ) ≤ a)
    (cap : 4*a+Stage.allowance d ≤ L) (i : I₀) :
    (∑ y ∈ (S).filter (fun y => e y = some i), ((Y).freeCount (f y):ℝ)) ≤ L := by
  refine rare (projected_inj B N) bound cap (fun x => ((Y).freeCount x:ℝ)) ?_ i
  intro U mem
  have sub : U ⊆ (S).image f := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    exact image_subset_image (filter_subset _ _)
  rw [live_sum R pads h U sub]
  exact h.tests U (chosen mem)

end
end MultiTotal.Physical
