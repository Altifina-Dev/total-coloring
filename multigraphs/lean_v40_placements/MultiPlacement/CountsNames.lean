import MultiPlacement.EarlyNames
import MultiPhysical.Layout
import MultiGroup.Names

/-! The boundary test counts precisely the vertices hit by original
names. At a grouped part no other active names meet these vertices.
At an ungrouped part the boundary test explicitly removes them. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host Physical MultiTotal.Group
open scoped Classical
noncomputable section

private theorem matching_hits {V E X F : Type} [DecidableEq F] (G : Graph V E)
    (H : Graph X F) (v : V ↪ X) (S : Finset V) (M : Finset E) (Y A : Finset F)
    (one : G.Matching M)
    (hit : ∀ x ∈ S, (H.star (Y ∩ A) (v x)).Nonempty ↔ (G.star M x).Nonempty) :
    Shortcut.boundaryHits H A Y (S.map v) = (incidences G M S:ℝ) := by
  rw [Shortcut.boundaryHits,filter_map,card_map,Nat.cast_inj,card_filter,incidences]
  refine sum_congr rfl fun x hx => ?_
  have le := one x
  dsimp only [Function.comp_apply]
  split
  · rename_i h
    exact Nat.le_antisymm (card_pos.mpr ((hit x hx).mp h)) le
  · rename_i h
    exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mt (hit x hx).mpr h))).symm

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    {C : Grouping P J} {μ N d : ℕ} {θ : ℝ} (Q : G.PadGraphs C.pads N d)
    [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]

local notation "H" => expanded C G Q
local notation "v" => orig C G N d
local notation "R" => reserved C G Q
local notation "O" => reserved C G Q (base C G Q)

private theorem boundary_count (Y F : Finset (H).EdgeType) (S : Finset V)
    (one : (H).Matching Y) (has : O ⊆ F)
    (off : ∀ x ∈ S, (H).star (Y ∩ F) (v x) ⊆ O) :
    Shortcut.boundaryHits H F Y (S.map v) = (incidences G (names C G Q Y) S:ℝ) := by
  refine matching_hits G H v S _ Y F (names_matching C G Q one) ?_
  intro x hx
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨q,rfl⟩ := (original C G Q _).mp (off x hx he)
    obtain ⟨mem,inc⟩ := (H).mem_star.mp he
    exact ⟨q.val,G.mem_star.mpr ⟨(at_name C G Q Y q).mpr (mem_inter.mp mem).1,
      (edge_inc C G Q x q).mp inc⟩⟩
  · rintro ⟨e,he⟩
    obtain ⟨mem,inc⟩ := G.mem_star.mp he
    obtain ⟨old,hit⟩ := (mem_names C G Q Y e).mp mem
    let q : G.keptEdges P := ⟨e,old⟩
    exact ⟨edge C G Q q,(H).mem_star.mpr ⟨mem_inter.mpr
      ⟨hit,has ((original C G Q _).mpr ⟨q,rfl⟩)⟩,(edge_inc C G Q x q).mpr inc⟩⟩

variable [DecidableEq V] (B : Packing C G μ d θ)

set_option maxHeartbeats 450000 in
theorem layout_count (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (Y : Finset (H).EdgeType) (one : (H).Matching Y) (i : Index C) :
    Shortcut.boundaryHits H ((layout B Q).boundary i) Y ((layout B Q).part i) =
      (incidences G (names C G Q Y) (part C i):ℝ) := by
  rcases i with ⟨j,w⟩ | i
  · refine boundary_count Q Y (R univ) (part C (.inl (j,w))) one
      (select_mono (activeGraph C G Q) (vertices C G N d) (subset_univ _)) ?_
    intro x hx
    have body : x ∈ C.body j := by
      cases w
      · exact mem_union_right _ hx
      · exact mem_union_left _ hx
    have out : v x ∉ Regions.ordinary C G N d := by
      intro hx'
      obtain ⟨l,hl,mem⟩ := (Regions.orig_ordinary C G x).mp hx'
      obtain ⟨k,off,inside⟩ := C.index body
      exact off (P.unique mem inside ▸ (mem_filter.mp hl).1)
    exact Contacts.off_base C G Q pads x out _ inter_subset_right
  · refine boundary_count Q Y O (P.part i.val) one Subset.rfl ?_
    intro x _ e he
    exact (mem_inter.mp ((H).mem_star.mp he).1).2

end
end MultiTotal.Placement
