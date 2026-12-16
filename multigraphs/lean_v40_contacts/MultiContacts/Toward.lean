import MultiRegions.Restored
import MultiRows.Regular

/-! Edges from an exterior vertex to a set of original vertices
retain their names under expansion. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E] [DecidableEq V]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "M" => expanded C G Q
local notation "v" => orig C G N d
local notation "A" => activeGraph C G Q
local notation "T" => vertices C G N d
local notation "R" => reserved C G Q
local notation "f" => G.activeOriginal P C.K C.opp Q

def toward (x : V) (S : Finset V) (e : ↥(G.activePad P C.K C.opp Q)) : Prop :=
  ∃ q, f q = e ∧ G.Inc x q.val ∧ G.other x q.val ∈ S

def lifted (q : G.keptEdges P) : ↥(ground C G Q) :=
  ⟨f q,base_sub C G Q (mem_map.mpr ⟨q,mem_univ _,rfl⟩)⟩

omit [DecidableEq V] in
theorem other_lifted (x : V) (q : G.keptEdges P) :
    (M).other (v x) (.inl (lifted C G Q q)) = v (G.other x q.val) := by
  rw [Graph.other,Graph.other]
  split
  · next h =>
      have eq : G.a q.val = x := (v).injective h
      rw [ite_eq_left eq]
      rfl
  · next h =>
      have ne : G.a q.val ≠ x := fun eq => h (congrArg v eq)
      rw [ite_eq_right ne]
      rfl

variable (x : V) (hx : P.exterior x)
    (O : Finset ↥(G.activePad P C.K C.opp Q)) (S : Finset V)

set_option maxHeartbeats 1300000 in
include hx in
theorem toward_star (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i)) :
    (((M).star (R O) (v x)).filter fun e => (M).other (v x) e ∈ S.map v) =
    (M).star (R (O.filter (toward C G Q x S))) (v x) := by
  have off : v x ∉ Regions.ordinary C G N d := by
    rintro h
    obtain ⟨i,_,hi⟩ := (Regions.orig_ordinary C G x).mp h
    exact hx i hi
  ext e
  rw [mem_filter,Graph.mem_star,Graph.mem_star,selected,selected]
  constructor
  · rintro ⟨⟨⟨a,ha,rfl⟩,inc⟩,hit⟩
    have old : (A).Inc (v x).val a.val := inc.imp (congrArg Subtype.val) (congrArg Subtype.val)
    obtain ⟨q,_,eq⟩ := mem_map.mp ((Regions.outside_base C G Q pads (v x) off _ old).mp a.property)
    have same : lifted C G Q q = a := Subtype.ext eq
    subst a
    refine ⟨⟨_,mem_filter.mpr ⟨ha,q,rfl,(G.activeOriginal_inc P C.K C.opp Q x q).mp old,
      ?_⟩,rfl⟩,inc⟩
    rw [other_lifted] at hit
    obtain ⟨y,hy,hy'⟩ := mem_map.mp hit
    exact (v).injective hy' ▸ hy
  · rintro ⟨⟨a,ha,rfl⟩,inc⟩
    obtain ⟨mem,q,eq,_,hit⟩ := mem_filter.mp ha
    have same : lifted C G Q q = a := Subtype.ext eq
    subst a
    refine ⟨⟨⟨_,mem,rfl⟩,inc⟩,?_⟩
    rw [other_lifted]
    exact mem_map.mpr ⟨_,hit,rfl⟩

end
end MultiTotal.Contacts
