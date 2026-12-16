import MultiRegions.Gap
import MultiRegions.Preimage
import MultiRegions.Restored

/-! For a set disjoint from ordinary padding, restoring all internal
original names gives the original induced edge count. Pulling back
the set preserves its size and its number of exterior vertices. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

private theorem inside_mem {V E : Type} [Fintype E] {G : Graph V E} {U : Finset V} {e : E} :
    e ∈ G.inside U ↔ G.a e ∈ U ∧ G.b e ∈ U :=
  mem_filter.trans (and_iff_right (mem_univ _))

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E] [DecidableEq V]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ} (Q : G.PadGraphs C.pads N d)
    [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i)) {k α : ℝ}

local notation "v" => orig C G N d
local notation "H" => expanded C G Q

include pads

theorem inside_restored (U : Finset V) (off : Disjoint (U.map v) (ordinary C G N d)) :
    (H).inside (U.map v) ∩ restored C G Q = (G.inside U).map (lift C G Q) := by
  ext e
  constructor
  · intro he
    obtain ⟨inc,mem⟩ := mem_inter.mp he
    obtain ⟨a,b⟩ := inside_mem.mp inc
    obtain ⟨q,rfl⟩ := lift_surj C G Q pads e mem (disjoint_left.mp off a)
    rw [lift_a,mem_map'] at a
    rw [lift_b,mem_map'] at b
    exact mem_map.mpr ⟨q,inside_mem.mpr ⟨a,b⟩,rfl⟩
  intro he
  obtain ⟨q,hq,rfl⟩ := mem_map.mp he
  refine mem_inter.mpr ⟨inside_mem.mpr ?_,lift_mem C G Q q⟩
  rw [lift_a,lift_b,mem_map',mem_map']
  exact inside_mem.mp hq

theorem density (gap : Gap C G N d k α) (T : Finset ↥(vertices C G N d))
    (off : Disjoint T (ordinary C G N d)) (small : (T.card:ℝ) ≤ (N:ℝ)*d)
    (whole : ∀ i, cores C G N d i ⊆ T ∨ Disjoint (cores C G N d i) T)
    (many : k/4*d ≤ ((T ∩ live C G N d).card:ℝ)) :
    2*Factor.count H (restored C G Q) T ≤ (1-α)*d*T.card := by
  obtain ⟨U,eq,avoid,full,liveEq⟩ := full_preimage C G T off whole
  rw [liveEq,card_map] at many
  subst T
  rw [card_map] at small
  rw [Factor.count,inside_restored C G Q pads U off,card_map,card_map]
  exact gap U avoid full (by exact_mod_cast small) many

end
end MultiTotal.Regions
