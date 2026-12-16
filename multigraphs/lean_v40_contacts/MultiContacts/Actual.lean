import MultiContacts.Toward
import MultiResidual.Allowed

/-! A selected ordinary part has no remaining internal name.
Each surviving incidence there comes from a distinct kept edge. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "A" => activeGraph C G Q
local notation "T" => vertices C G N d
local notation "R" => reserved C G Q
local notation "f" => G.activeOriginal P C.K C.opp Q
local notation "O" => reserved C G Q (base C G Q)

theorem base_limit (x : V) :
    ((M).star O (v x)).card ≤ (G.star (G.keptEdges P) x).card := by
  rw [star_card G A T v,orig_val,← G.spanning_deg]
  have sub : (A).star (keepSet A T (base C G Q)) (.inl x) ⊆
      ((G.spanning (G.keptEdges P)).star univ x).map f := by
    intro e he
    obtain ⟨hit,inc⟩ := (A).mem_star.mp he
    obtain ⟨q,_,rfl⟩ := mem_map.mp ((mem_keepSet _ _ _ _).mp hit).1
    exact mem_map.mpr ⟨q,(Graph.mem_star _).mpr ⟨mem_univ _,
      (G.activeOriginal_inc P C.K C.opp Q x q).mp inc⟩,rfl⟩
  exact (card_le_card sub).trans_eq (card_map _)

variable [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]

theorem internal_empty (i : I) (fix : P.opposite i = i) (D : Finset (M).EdgeType)
    (raw : ∀ x ∈ P.part i, (M).star D (v x) ⊆ O) :
    (M).inside ((P.part i).map v) ∩ D = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨both,mem⟩ := mem_inter.mp he
  simp only [Graph.inside,mem_filter,mem_univ,true_and] at both
  obtain ⟨aa,b⟩ := both
  obtain ⟨x,hx,ax⟩ := mem_map.mp aa
  obtain ⟨y,hy,by'⟩ := mem_map.mp b
  have old := raw x hx ((M).mem_star.mpr ⟨mem,.inl ax.symm⟩)
  obtain ⟨a,ha,rfl⟩ := (selected A T _ _).mp old
  obtain ⟨q,_,eq⟩ := mem_map.mp ha
  have same : lifted C G Q q = a := Subtype.ext eq
  subst a
  have xe : x = G.a q.val := (v).injective ax
  have ye : y = G.b q.val := (v).injective by'
  apply (mem_filter.mp q.property).2 i
  rw [G.retained_ordinary P i fix]
  exact mem_filter.mpr ⟨mem_univ _,xe ▸ hx,ye ▸ hy⟩

variable [DecidableEq V]

set_option maxHeartbeats 420000 in
omit [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType] in
theorem off_base (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (x : V) (out : v x ∉ Regions.ordinary C G N d)
    (D : Finset (M).EdgeType) (sub : D ⊆ R univ) :
    (M).star D (v x) ⊆ O := by
  intro e he
  obtain ⟨mem,inc⟩ := (M).mem_star.mp he
  obtain ⟨a,_,rfl⟩ := (selected A T _ _).mp (sub mem)
  have old : (A).Inc (v x).val a.val := inc.imp (congrArg Subtype.val) (congrArg Subtype.val)
  exact (mem_select A T _ _).mpr ((Regions.outside_base C G Q pads (v x) out _ old).mp a.property)

end
end MultiTotal.Contacts
