import MultiRegions.Base
import MultiPhysical.Paired

/-! Outside ordinary padding only original vertices remain. An active
incidence there comes from an original kept edge. Restoring any other
original name places both endpoints in the ordinary region or together
in one mixed core. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E] [DecidableEq V]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ}

local notation "T" => vertices C G N d
local notation "O" => ordinary C G N d
local notation "v" => orig C G N d

theorem orig_ordinary (y : V) :
    v y ∈ O ↔ ∃ i ∈ (mixed C).K, y ∈ P.part i := by
  rw [mem_ordinary,orig_live_iff,orig_val]
  constructor
  · rintro ⟨vis,inside⟩
    have ne : ¬ P.exterior y :=
      fun hy => ((C.pad_inner G _).mp inside).2 ⟨y,hy,rfl⟩
    obtain ⟨i,hi⟩ := not_forall.mp ne
    have mem := not_not.mp hi
    exact ⟨i,vis i mem,mem⟩
  · rintro ⟨i,hi,hx⟩
    refine ⟨fun j hj => P.unique hx hj ▸ hi,?_⟩
    let l : ↥C.K := ⟨i,(mem_filter.mp hi).1⟩
    exact (inner_univ_iff _ _).mpr ⟨l,.inl (.inl ⟨y,hx⟩),rfl⟩

theorem outside (x : ↥T) (hx : x ∉ O) :
    ∃ y, v y = x ∧ ∀ i ∈ (mixed C).K, y ∉ P.part i := by
  rcases x with ⟨y | a,mem⟩
  · refine ⟨y,rfl,fun i hi hit => hx ?_⟩
    exact (orig_ordinary C G y).mpr ⟨i,hi,hit⟩
  · apply (hx _).elim
    have vis := ((mem_vertices C G N d _).mp mem).resolve_right (by simp)
    have off : ¬ C.inside (.inr a : V ⊕ C.Aux G N d) := by
      rintro ⟨_,_,_,eq⟩
      contradiction
    refine (mem_ordinary C G _).mpr
      ⟨(mem_live C G N d _).mpr ⟨vis,off⟩,(C.pad_inner G _).mpr ⟨off,?_⟩⟩
    rintro ⟨_,_,eq⟩
    contradiction

variable (Q : G.PadGraphs C.pads N d)

local notation "H" => expanded C G Q
local notation "A" => activeGraph C G Q
local notation "U" => G.activePad P C.K C.opp Q

set_option maxHeartbeats 1500000 in
theorem outside_base (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (x : ↥T) (hx : x ∉ O) (e : ↥U) (inc : (A).Inc x.val e) :
    e ∈ ground C G Q ↔ e ∈ base C G Q := by
  refine ⟨fun he => ?_,fun he => base_sub C G Q he⟩
  obtain ⟨y,rfl,off⟩ := outside C G x hx
  have raw : (G.padHost C.pads Q).Inc (.inl y) e.val := inc
  have left : e.val.isLeft := by
    by_cases out : C.pads.exterior y
    · obtain ⟨q,eq⟩ := G.padExterior_inc C.pads Q out raw
      rw [← eq]
      rfl
    obtain ⟨i,no⟩ := not_forall.mp out
    have hi := not_not.mp no
    have pair : C.pads.opposite i ≠ i := fun same =>
      off i.val (mem_filter.mpr ⟨i.property,congrArg Subtype.val same⟩) hi
    have hk := Stage.keep_paired G C.pads Q U ⊥ pads (fun _ _ h => False.elim h)
      pair hi (e := .inl e) inc
    obtain ⟨l,r⟩ := (mem_kept _ _ _).mp he
    have nonvirt := hk.mp ⟨(mem_vertices _ _ _ _ _).mp l,(mem_vertices _ _ _ _ _).mp r⟩
    obtain ⟨a,eq,ha⟩ := (Stage.base_mem G C.pads Q U ⊥).mp nonvirt
    exact Sum.inl.inj eq ▸ ha
  have real : G.hostReal C.pads Q e.val := by
    by_contra no
    have mem : e.val ∈ ((G.padHost C.pads Q).star U (.inl y)).filter
        (fun z => ¬ G.hostReal C.pads Q z) :=
      mem_filter.mpr ⟨(G.padHost C.pads Q).mem_star.mpr ⟨e.property,raw⟩,no⟩
    rw [G.hostReal_complement] at mem
    have right := (mem_filter.mp mem).2
    rcases e with ⟨a|a,_⟩
    · cases right
    · cases left
  rcases e with ⟨(f | f) | f,hf⟩
  · let q : G.keptEdges P := ⟨f.val,(G.activePad_original P C.K C.opp Q f).mp hf⟩
    exact mem_map.mpr ⟨q,mem_univ _,rfl⟩
  · exact False.elim real
  · exact False.elim real

variable [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]

theorem restore_location :
    ∀ e ∈ restored C G Q \ reserved C G Q univ,
      ((H).a e ∈ O ∧ (H).b e ∈ O) ∨ ∃ i, (H).a e ∈ cores C G N d i ∧
        (H).b e ∈ cores C G N d i := by
  intro e he
  obtain ⟨hr,off⟩ := mem_sdiff.mp he
  obtain ⟨q,hq,rfl⟩ := mem_map.mp ((mem_union.mp hr).resolve_left off)
  have miss : ¬ ∀ i, q ∉ G.retainedPart P i :=
    fun all => (mem_compl.mp hq) (mem_filter.mpr ⟨mem_univ _,all⟩)
  obtain ⟨i,no⟩ := not_forall.mp miss
  have hi := not_not.mp no
  have ha := G.retained_at P (.inl rfl) hi
  have hb := G.retained_at P (.inr rfl) hi
  by_cases fixed : i ∈ (mixed C).K
  · have eq : P.opposite i = i := (mem_filter.mp fixed).2
    rw [eq] at ha hb
    exact .inl ⟨(orig_ordinary C G _).mpr ⟨i,fixed,ha.elim id id⟩,
      (orig_ordinary C G _).mpr ⟨i,fixed,hb.elim id id⟩⟩
  obtain ⟨j,hj⟩ := (mixed C).cover i fixed
  have mem (x : V) (mx : x ∈ P.part i ∨ x ∈ P.part (P.opposite i)) :
      v x ∈ cores C G N d j := by
    rw [cores,Physical.union_eq]
    refine mem_map.mpr ⟨x,((mixed C).mem_body j x).mpr ?_,rfl⟩
    rcases hj with rfl | rfl
    · exact mx
    · rw [P.inv] at mx
      exact mx.symm
  exact .inr ⟨j,mem _ ha,mem _ hb⟩

end
end MultiTotal.Regions
