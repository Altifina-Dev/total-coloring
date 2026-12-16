import MultiContacts.VirtualRegion

/-! At an original vertex the names from the active host come
from the original graph or a virtual edge. In particular, the
port matching has no such incidences. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "T" => vertices C G N d
local notation "M" => expanded C G Q
local notation "H" => G.padHost C.pads Q
local notation "v" => orig C G N d
local notation "A" => activeGraph C G Q
local notation "R" => reserved C G Q

private theorem names_raw (x : V) (q : ↥(G.activePad P C.K C.opp Q))
    (inc : (H).Inc (.inl x) q.val) :
    q ∈ base C G Q ∨ q.val ∈ G.virt C.pads Q := by
  by_cases real : G.hostReal C.pads Q q.val
  · rcases q with ⟨(f | f) | f,hf⟩
    · let g : G.keptEdges P := ⟨f.val,(G.activePad_original P C.K C.opp Q f).mp hf⟩
      exact .inl (mem_map.mpr ⟨g,mem_univ _,rfl⟩)
    · exact False.elim real
    · exact False.elim real
  have mem : q.val ∈ ((H).star (G.activePad P C.K C.opp Q) (.inl x)).filter
      (fun z => ¬ G.hostReal C.pads Q z) :=
    mem_filter.mpr ⟨(H).mem_star.mpr ⟨q.property,inc⟩,real⟩
  rw [G.hostReal_complement] at mem
  exact .inr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2⟩)

theorem names_orig (x : V) {e : (M).EdgeType} (he : e ∈ R univ)
    (inc : (M).Inc (v x) e) :
    e ∈ R (base C G Q) ∨ e ∈ Regions.virtualNames C G Q := by
  obtain ⟨q,_,rfl⟩ := (selected A T _ _).mp he
  have raw : (H).Inc (.inl x) q.val.val := inc.imp (congrArg Subtype.val) (congrArg Subtype.val)
  rcases names_raw C G Q x q.val raw with old | virt
  · exact .inl ((mem_select A T _ _).mpr old)
  · exact .inr ((Regions.mem_virtual C G Q _).mpr ⟨q,virt,rfl⟩)

theorem base_endpoint (x : ↥T) {e : (M).EdgeType}
    (he : e ∈ R (base C G Q)) (inc : (M).Inc x e) : ∃ y, v y = x := by
  obtain ⟨q,hq,rfl⟩ := (selected A T _ _).mp he
  obtain ⟨z,_,eq⟩ := mem_map.mp hq
  have raw : (A).Inc x.val q.val := inc.imp (congrArg Subtype.val) (congrArg Subtype.val)
  rw [← eq] at raw
  rcases raw with a | b
  · exact ⟨G.a z.val,Subtype.ext a⟩
  · exact ⟨G.b z.val,Subtype.ext b⟩

end
end MultiTotal.Contacts
