import MultiCut.Origin

/-! Every paired orbit is represented in the active partition.
The conclusion is independent of the orientation used to enumerate it. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {ε : ℝ}

local notation "R₀" => narrow (H) (X) R
local notation "R₁" => narrow (H) (X) R'
local notation "M₀" => coreMass (H₀) (R₀) A B (k:ℝ)
local notation "Q₁" => Walk.step A B (actual (H₀) (R₁) (k:ℝ))
local notation "E₀" => assign S (M₀) ε

local notation "ι" => original G P N d

omit [Fintype K] in
theorem original_live (ss : S.map (put (X)) = live G P N d)
    {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i) :
    (ι) x ∉ S := by
  intro h
  have m : Sum.inl x ∈ live G P N d := ss ▸ mem_map.mpr ⟨_,h,rfl⟩
  exact hi ((mem_live G P).mp m i ((block_pad G P _ _).mpr (block_original G P N d hx)))

omit [Fintype K] in
theorem orbit_map (sides : Sides G P (X) A B) (a : K) :
    ∃ i, A a ∪ B a = (P.part i ∪ P.part (P.opposite i)).map (ι) := by
  obtain ⟨i,_,h₁,h₂⟩ := sides a
  refine ⟨i, map_injective (put (X)) ?_⟩
  rw [map_union, h₁, h₂, ← map_union, map_map]
  rfl

omit [Fintype K] in
theorem all_orbits (sides : Sides G P (X) A B) (zones : Zones A B S)
    (ss : S.map (put (X)) = live G P N d)
    (ne : ∀ i, P.opposite i ≠ i → (P.part i).Nonempty)
    {i : I} (hi : P.opposite i ≠ i) :
    ∃ a : K, A a ∪ B a = (P.part i ∪ P.part (P.opposite i)).map (ι) := by
  obtain ⟨x,hx⟩ := ne i hi
  obtain ⟨a,ha⟩ := zones.cover _ (original_live G P ss hi hx)
  obtain ⟨b,hb⟩ := orbit_map G P sides a
  rw [hb, mem_map'] at ha
  rcases mem_union.mp ha with h | h
  · exact ⟨a,by rw [P.unique hx h]; exact hb⟩
  · refine ⟨a,?_⟩
    rw [P.unique hx h, P.inv, union_comm (P.part (P.opposite b))]
    exact hb

end
end MultiTotal.Stage
