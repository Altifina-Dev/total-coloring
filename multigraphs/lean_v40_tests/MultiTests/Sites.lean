import MultiTests.Family
import MultiTests.Active
import MultiTests.Support

/-! The three types of test cover the reserve jumps, both
shores of each core and all parts in the boundary estimates.
The exterior constraints use the same neighborhood tests. -/

namespace MultiTotal.Tests

open Finset Graph TotalColoring.Host Physical Regions
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N : ℕ} {θ : ℝ} (C : Grouping P J)
    (G : Graph V E) (Q : G.PadGraphs C.pads N d)
    [DecidableEq (G.padHost C.pads Q).EdgeType]

local notation "G₀" => expanded C G Q
local notation "H₀" => reserved C G Q univ
local notation "S₀" => live C G N d
local notation "T" => vertices C G N d
local notation "v₀" => orig C G N d
local notation "C₀" => cores C G N d

variable [Fintype I] [Fintype J]

omit [DecidableEq V] [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType] in
theorem neighbor [DecidableRel G.underlying.Adj] (S : Finset V)
    (keep : ∀ x ∈ S, ∀ y ∈ S, G.underlying.Adj x y → ∃ e ∈ G.keptEdges P, G.Joins e x y)
    (x : V) (hx : x ∈ S) :
    ∃ Z ∈ family C G Q, (S.filter (G.underlying.Adj x)).map (v₀) ⊆ Z := by
  refine ⟨_,(mem_family C G Q _).mpr (.inl ⟨v₀ x,rfl⟩),?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
  obtain ⟨mem,adj⟩ := mem_filter.mp hy
  obtain ⟨e,he,hit⟩ := keep x hx y mem adj
  exact kept_neighbor C G Q x y e he hit

omit [DecidableEq V] in
theorem checks (O : Finset ↥(G.activePad P C.K C.opp Q)) :
    Shortcut.ActiveTests (G₀) (reserved C G Q O) (A C G N d)
      (Physical.B C G N d) (family C G Q) := by
  constructor
  · intro x
    exact ⟨_,(mem_family C G Q _).mpr (.inl ⟨x,rfl⟩),reserve_neighbor C G Q O x⟩
  intro i
  exact ⟨_,(mem_family C G Q _).mpr (.inr (.inr ⟨i,rfl⟩)),Subset.refl _⟩

omit [Fintype V] [Fintype I] [Fintype J] [DecidableEq V] in
theorem part_sub (i : Physical.Index C) : ∃ j, Physical.part C i ⊆ P.part j := by
  rcases i with ⟨j,w⟩|j
  · cases w
    · refine ⟨P.opposite (C.head j),?_⟩
      change C.R j ⊆ _
      unfold Grouping.R
      split
      · exact empty_subset _
      exact Subset.refl _
    exact ⟨C.head j,Subset.refl _⟩
  exact ⟨j.val,Subset.refl _⟩

variable {C G} (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)

omit [DecidableEq E] in
theorem watch_layout (i : Physical.Index C) :
    ∃ Z ∈ family C G Q, (layout B Q).part i ⊆ Z := by
  obtain ⟨j,hj⟩ := part_sub C i
  refine ⟨_,(mem_family C G Q _).mpr (.inr (.inl ⟨j,rfl⟩)),?_⟩
  exact map_subset_map.mpr hj

theorem sites [DecidableEq (G.padHost C.pads Q).EdgeType]
    (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    (bounds : G.PadBounds P N d) (np : 1 ≤ N)
    (upper : ∀ i, ((cores C G N d i).card:ℝ) ≤ ((N:ℝ)+2)*d)
    (O : Finset ↥(G.activePad P C.K C.opp Q)) :
    Shortcut.ActiveSites (expanded C G Q) (reserved C G Q O) (A C G N d)
      (Physical.B C G N d) (layout B Q) (family C G Q) d N := by
  refine ⟨upper,Rows.degree C G Q reg O,?_,layout_disjoint B Q,checks C G Q O,watch_layout B Q⟩
  intro i
  obtain ⟨Z,hZ,sub⟩ := watch_layout B Q i
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (size C G Q reg bounds np upper Z hZ)

end
end MultiTotal.Tests
