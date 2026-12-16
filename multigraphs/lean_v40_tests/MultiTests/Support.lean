import MultiRegions.Base
import MultiPhysical.Layout

/-! Every reserve jump belongs to a neighborhood of the
surviving host. The same neighborhoods cover the original
exterior contacts, regardless of the choice of reserve. -/

namespace MultiTotal.Tests

open Finset Graph TotalColoring.Host Physical Regions
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    [DecidableEq E] {μ d N : ℕ} {θ : ℝ} (C : Grouping P J)
    (G : Graph V E) (Q : G.PadGraphs C.pads N d)
    [DecidableEq (G.padHost C.pads Q).EdgeType]

local notation "G₀" => expanded C G Q
local notation "H₀" => reserved C G Q univ
local notation "S₀" => live C G N d
local notation "T" => vertices C G N d
local notation "v₀" => orig C G N d
local notation "C₀" => cores C G N d

theorem reserve_neighbor (O : Finset ↥(G.activePad P C.K C.opp Q))
    (x y : ↥T) (hit : (reserved C G Q O ∩ (G₀).bundle x y).Nonempty) :
    y ∈ ((G₀).view (H₀)).neighborFinset x := by
  obtain ⟨e,he⟩ := hit
  obtain ⟨mem,edge⟩ := mem_inter.mp he
  refine (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨e,
    select_mono (activeGraph C G Q) (T) (subset_univ O) mem,?_⟩
  simp only [Graph.bundle,mem_filter,mem_univ,true_and] at edge
  obtain ⟨ne,ax,ay⟩ := edge
  unfold Graph.Joins
  unfold Graph.Inc at ax ay
  grind

omit [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType] in
theorem kept_neighbor (x y : V) (e : E) (he : e ∈ G.keptEdges P) (hit : G.Joins e x y) :
    v₀ y ∈ ((G₀).view (H₀)).neighborFinset (v₀ x) := by
  let a := G.activeOriginal P C.K C.opp Q ⟨e,he⟩
  have ha : a ∈ ground C G Q := base_sub C G Q (mem_map.mpr ⟨_,mem_univ _,rfl⟩)
  let b : ↥(ground C G Q) := ⟨a,ha⟩
  refine (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨.inl b,
    (mem_select (activeGraph C G Q) (T) univ b).mpr (mem_univ _),?_⟩
  have l : (G₀).a (.inl b) = v₀ (G.a e) := Subtype.ext rfl
  have r : (G₀).b (.inl b) = v₀ (G.b e) := Subtype.ext rfl
  rw [Graph.Joins,l,r]
  exact hit.imp (fun h => ⟨congrArg (v₀) h.1,congrArg (v₀) h.2⟩)
    (fun h => ⟨congrArg (v₀) h.1,congrArg (v₀) h.2⟩)

end
end MultiTotal.Tests
