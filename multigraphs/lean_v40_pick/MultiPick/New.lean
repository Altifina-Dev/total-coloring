import MultiRecolor.New
import MultiMoving.Realize
import MultiShortcut.Estimates

/-! No packed insertion can reuse a matching name or a transfer
insertion. As in MultiRecolor.New, testing the ordered endpoint pair
suffices even in the presence of parallel edges. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype C] [DecidableEq C] {G : Graph V E} {R : Finset E}
    {A B : I → Finset V} {U Y : C → Finset E} {S : Finset V}
    {d n m μ : ℕ} {u κ g z γ T τ : ℝ} {K : Trial V C m → Prop}
    {X : System C S m T τ} {H : System.Transfers V C}
    {x : Index (misses G U S) → Pick V n}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (pack : X.Pack H K)
    (swaps : Shortcut.Swaps G R U S A B u x Y d κ g)
    (ins : H.inserted = insertPairs G R ∅ u (extra A B (remain (actual G R u))) x)

local notation "L" => extra A B (remain (actual G R u))

include spec pack swaps ins

theorem PathEstimates.packEdges_fresh (i j : C) :
    Disjoint (packEdges G R ∅ u (L) K i) (Y j) := by
  refine disjoint_left.mpr ?_
  intro e he old
  simp only [swaps.names,switched,mem_union,mem_filter] at old
  rcases old with base | add
  · exact disjoint_left.mp (spec.avoid j) base.1
      (mem_sdiff.mp (packEdges_subset G R ∅ u (L) K i he)).1
  apply packEdges_not_inserted G R ∅ u (L) pack he
  rw [ins]
  exact mem_image_of_mem (fun a => (G.a a,G.b a)) (mem_biUnion.mpr ⟨j,mem_univ _,add⟩)

theorem PathEstimates.packSwitch
    (closed : ∀ c, ∀ e ∈ Y c, G.a e ∈ packSites K c ↔ G.b e ∈ packSites K c) :
    SwitchData G Y (packSites K) (packEdges G R ∅ u (L) K) :=
  ⟨swaps.matchings,swaps.separate,closed,packEdges_matching G R ∅ u _ pack,
    packEdges_distinct G R ∅ u _ pack,spec.packEdges_fresh pack swaps ins,
    packEdges_support G R ∅ u _ K⟩

end
end MultiTotal.Shortcut
