import MultiContacts.VirtualRegion
import MultiContacts.VirtualReserve
import MultiOdd.Away

/-! Any later deletion that preserves the remaining virtual names
in one padding graph leaves the required number of incidences away
from every disjoint part. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical Division
open scoped Classical
noncomputable section

private theorem away_of_inside {X F : Type} [Fintype F] (G : Graph X F)
    {x : X} {e : F} {S T : Finset X} (sep : Disjoint S T)
    (inside : e ∈ G.inside S) (inc : G.Inc x e) : e ∈ Odd.away G T x := by
  obtain ⟨a,b⟩ := (mem_filter.mp inside).2
  exact G.mem_star.mpr ⟨mem_filter.mpr ⟨mem_univ _,disjoint_left.mp sep a,
    disjoint_left.mp sep b⟩,inc⟩

private theorem avoid_region {X F : Type} [Fintype F] [DecidableEq F]
    (G : Graph X F) {x : X} {S T : Finset X} {A U L D : Finset F} {b : ℝ}
    (sep : Disjoint S T) (sub : A ⊆ U) (inside : G.star U x ⊆ G.inside S)
    (low : b ≤ ((G.star (A ∩ L) x).card:ℝ)) (keep : G.inside S ∩ U ∩ L ⊆ D) :
    b ≤ ((Odd.away G T x ∩ D).card:ℝ) := by
  refine low.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro e he
  obtain ⟨mem,inc⟩ := G.mem_star.mp he
  obtain ⟨hit,remaining⟩ := mem_inter.mp mem
  have on := inside (G.mem_star.mpr ⟨sub hit,inc⟩)
  exact mem_inter.mpr ⟨away_of_inside G sep on inc,
    keep (mem_inter.mpr ⟨mem_inter.mpr ⟨on,sub hit⟩,remaining⟩)⟩

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j r : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "V₀" => vertices C G N d
local notation "M" => expanded C G Q

variable (h : Entry.Reserved R.frame O k N j z)
    (virt : R.W = G.virt C.pads Q)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (regularity : ∀ v, G.deg v = d) (bounds : G.PadBounds P N d) (large : 10 ≤ d)
    (cost : 4*(d:ℝ)^((7:ℝ)/8) + (a₁ p z+5) ≤ z*d/2)
    {Y₁ Y₂ : Fin r → Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}
    (i : C.K) (fixed : C.pads.opposite i = i)
    (x : ↥(vertices C G N d)) (hx : x ∈ padRegion C G N d i)
    (used : (((expanded C G Q).star (reserved C G Q O ∩
      (univ.biUnion Y₁ ∪ univ.biUnion Y₂)) x).card:ℝ) ≤ 2*(d:ℝ)^((7:ℝ)/8))
    (T : Finset ↥(vertices C G N d)) (sep : Disjoint (padRegion C G N d i) T)

include h virt pads regularity bounds large cost fixed hx used sep

set_option maxHeartbeats 350000 in
theorem virtual_away {D : Finset (Edge (activeGraph C G Q) (vertices C G N d) E)}
    (keep : (M).inside (padRegion C G N d i) ∩ Regions.virtualNames C G Q ∩
      Residual.left C G Q Y₂ ⊆ D) :
    0.8*(k:ℝ) ≤ ((Odd.away (M) T x ∩ D).card:ℝ) := by
  have ordinary := padRegion_ordinary C G i fixed hx
  have lower := virtual_survival R h virt pads regularity bounds large (Y₁ := Y₁) (Y₂ := Y₂)
    cost x ordinary used
  have raw : reserved C G Q (O ∩ R.frame.virtual) ⊆ Regions.virtualNames C G Q := by
    rw [← virtual_names R virt]
    exact select_mono (activeGraph C G Q) (V₀) inter_subset_right
  exact avoid_region (M) sep raw (virtual_internal C G Q i x hx) lower keep

set_option maxHeartbeats 350000 in
theorem virtual_left :
    0.8*(k:ℝ) ≤ ((Odd.away (M) T x ∩ Residual.left C G Q Y₂).card:ℝ) :=
  virtual_away R h virt pads regularity bounds large cost (Y₁ := Y₁) (Y₂ := Y₂)
    i fixed x hx used T sep (D := Residual.left C G Q Y₂) inter_subset_right

end
end MultiTotal.Contacts
