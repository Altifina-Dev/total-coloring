import MultiTotalNext.PadPrune
import MultiTotalNext.RoundTrace

/-!
## Short neighbors lie in a single padding block

At a short vertex the nonvirtual base is isolated. Every remaining
incident name is an edge of a padding graph, whose two endpoints have
the same block index.
-/

namespace MultiTotal.Graph

open Finset SimpleGraph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (J : G.PadGraphs P N d)

theorem short_neighbor_block (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (J i))
    (y x : G.PadVertex P N d) (hx : x ∈ ((G.padHost P J).view univ).neighborFinset y)
    (hs : x ∈ (G.pruneLayout pads).short) :
    (G.pruneLayout pads).block x = (G.pruneLayout pads).block y := by
  let A := G.padEmbed P N d
  let K := TotalColoring.Host.join A J
  rw [mem_neighborFinset] at hx
  obtain ⟨e, _, he⟩ := hx
  rcases e with e | e
  · have inc : (G.nonvirtual P N d).Inc x e := by
      change (G.nonvirtual P N d).Joins e y x at he
      exact he.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    have pos : 0 < (G.nonvirtual P N d).deg x := card_pos.mpr
      ⟨e, (G.nonvirtual P N d).mem_star.mpr ⟨mem_univ _, inc⟩⟩
    obtain ⟨_, i, z, eq⟩ := mem_filter.mp hs
    rw [← eq, G.nonvirtual_short] at pos
    exact (lt_irrefl _ pos).elim
  · change (simpleNames K).Joins e y x at he
    have adj : K.Adj x y := by
      rcases he with ⟨hy, hx⟩ | ⟨hx, hy⟩
      · rw [← hx, ← hy]
        exact (simpleNames_adj K e).symm
      · rw [← hx, ← hy]
        exact simpleNames_adj K e
    obtain ⟨i, u, v, hu, hv, _⟩ := adj
    change padIndex A x = padIndex A y
    rw [← hu, ← hv, padIndex_at A (G.padEmbed_sep P N d), padIndex_at A (G.padEmbed_sep P N d)]

end
end MultiTotal.Graph
