import MultiContacts.Toward
import MultiResidual.Allowed
import MultiDivision.Projection

/-! Recover the original uncolored names, with their two original
endpoints, by pulling back the surviving active names. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d r : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "T" => vertices C G N d
local notation "H" => expanded C G Q
local notation "v" => orig C G N d
local notation "A" => activeGraph C G Q
local notation "O" => reserved C G Q (base C G Q)

def edge : ↥(G.keptEdges P) ↪ (H).EdgeType where
  toFun q := .inl (Contacts.lifted C G Q q)
  inj' := by
    intro a b eq
    exact (G.activeOriginal P C.K C.opp Q).injective (congrArg Subtype.val (Sum.inl.inj eq))

theorem original (e : (H).EdgeType) :
    e ∈ O ↔ ∃ q, edge C G Q q = e := by
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩ := (selected A T _ _).mp he
    obtain ⟨q,_,eq⟩ := mem_map.mp ha
    exact ⟨q,congrArg Sum.inl (show Contacts.lifted C G Q q = a from Subtype.ext eq)⟩
  · rintro ⟨q,rfl⟩
    exact (mem_select A T _ _).mpr (mem_map.mpr ⟨q,mem_univ _,rfl⟩)

def names (Y : Finset (H).EdgeType) : Finset E :=
  ((univ : Finset ↥(G.keptEdges P)).filter fun e => edge C G Q e ∈ Y).map
    (Function.Embedding.subtype _)

variable (Y : Finset (Edge (activeGraph C G Q) (vertices C G N d) E))

theorem mem_names (e : E) :
    e ∈ names C G Q Y ↔ ∃ he : e ∈ G.keptEdges P, edge C G Q ⟨e,he⟩ ∈ Y := by
  simp only [names,mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨a,ha⟩,hit,rfl⟩
    exact ⟨ha,hit⟩
  · rintro ⟨he,h⟩
    exact ⟨⟨e,he⟩,h,rfl⟩

theorem names_sub : names C G Q Y ⊆ G.keptEdges P :=
  fun e he => ((mem_names C G Q Y e).mp he).choose

theorem at_name (e : G.keptEdges P) :
    e.val ∈ names C G Q Y ↔ edge C G Q e ∈ Y := by
  rw [mem_names]
  exact ⟨fun h => h.choose_spec,fun h => ⟨e.property,h⟩⟩

theorem names_union [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (M : Fin r → Finset (H).EdgeType) :
    names C G Q (univ.biUnion M) = univ.biUnion (fun c => names C G Q (M c)) := by
  ext e
  simp only [mem_names,mem_biUnion,mem_univ,true_and]
  exact exists_comm

theorem names_left [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (M : Fin r → Finset (H).EdgeType) :
    names C G Q (Residual.left C G Q M) =
      G.keptEdges P \ univ.biUnion (fun c => names C G Q (M c)) := by
  rw [← names_union]
  ext e
  by_cases he : e ∈ G.keptEdges P
  · rw [mem_sdiff,and_iff_right he,at_name C G Q _ ⟨e,he⟩,at_name C G Q _ ⟨e,he⟩]
    rw [Residual.left,mem_sdiff,and_iff_right]
    exact (mem_select A T _ _).mpr (mem_univ _)
  · exact iff_of_false (fun h => he (names_sub C G Q _ h)) (fun h => he (mem_sdiff.mp h).1)

end
end MultiTotal.Placement
