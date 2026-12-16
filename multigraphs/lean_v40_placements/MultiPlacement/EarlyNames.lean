import MultiPlacement.Names
import MultiContacts.Actual

/-! Restricting to original names preserves each matching. At exterior
vertices it also preserves every incidence of the selected edges. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "H" => expanded C G Q
local notation "v" => orig C G N d

theorem edge_inc (x : V) (q : G.keptEdges P) :
    (H).Inc (v x) (edge C G Q q) ↔ G.Inc x q.val := by
  change v (G.a q.val) = v x ∨ v (G.b q.val) = v x ↔ _
  simp only [Graph.Inc,(v).injective.eq_iff]

theorem names_matching {Y : Finset (H).EdgeType} (one : (H).Matching Y) :
    G.Matching (names C G Q Y) := by
  intro x
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨a,ha⟩ := G.mem_star.mp he
  obtain ⟨b,hb⟩ := G.mem_star.mp hf
  obtain ⟨i,hi⟩ := (mem_names C G Q Y e).mp a
  obtain ⟨j,hj⟩ := (mem_names C G Q Y f).mp b
  have eq := card_le_one.mp (one (v x)) _ ((H).mem_star.mpr
    ⟨hi,(edge_inc C G Q x ⟨e,i⟩).mpr ha⟩) _ ((H).mem_star.mpr
    ⟨hj,(edge_inc C G Q x ⟨f,j⟩).mpr hb⟩)
  exact congrArg (fun q : G.keptEdges P => q.val) ((edge C G Q).injective eq)

theorem names_disjoint {Y Z : Finset (H).EdgeType} (dis : Disjoint Y Z) :
    Disjoint (names C G Q Y) (names C G Q Z) := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨_,i⟩ := (mem_names C G Q Y e).mp he
  obtain ⟨_,j⟩ := (mem_names C G Q Z e).mp hf
  exact disjoint_left.mp dis i j

variable [DecidableEq V]

set_option maxHeartbeats 480000 in
theorem exterior_star (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (Y : Finset (H).EdgeType) (sub : Y ⊆ reserved C G Q univ) (x : V) (hx : P.exterior x) :
    (G.star (names C G Q Y) x).card = ((H).star Y (v x)).card := by
  have off : v x ∉ Regions.ordinary C G N d := by
    intro h
    obtain ⟨i,_,hi⟩ := (Regions.orig_ordinary C G x).mp h
    exact hx i hi
  rw [names,Graph.star,filter_map,card_map]
  apply card_bij (fun q _ => edge C G Q q)
  · intro q hq
    obtain ⟨a,b⟩ := mem_filter.mp hq
    exact (H).mem_star.mpr ⟨(mem_filter.mp a).2,(edge_inc C G Q x q).mpr b⟩
  · exact fun _ _ _ _ eq => (edge C G Q).injective eq
  · intro e he
    obtain ⟨q,rfl⟩ := (original C G Q _).mp (Contacts.off_base C G Q pads x off Y sub he)
    obtain ⟨a,b⟩ := (H).mem_star.mp he
    exact ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,
      (edge_inc C G Q x q).mp b⟩,rfl⟩

end
end MultiTotal.Placement
