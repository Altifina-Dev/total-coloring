import MultiRegions.Virtual
import MultiRegions.Outside

/-! The remaining vertices of each padding graph include all its
ordinary original vertices, ports and auxiliary vertices. A virtual
edge at one of these vertices stays inside the same padding graph. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ}

local notation "T" => vertices C G N d
local notation "U" => G.padEmbed C.pads N d

def padRegion (N d : ℕ) (i : C.K) : Finset ↥(vertices C G N d) :=
  univ.filter fun x => x.val ∈ padSet (G.padEmbed C.pads N d) i

theorem mem_padRegion (i : C.K) (x : ↥T) :
    x ∈ padRegion C G N d i ↔ x.val ∈ padSet U i := by
  simp only [padRegion,mem_filter,mem_univ,true_and]

theorem orig_padRegion (i : C.K) (x : V) :
    orig C G N d x ∈ padRegion C G N d i ↔ x ∈ P.part i.val := by
  rw [mem_padRegion,orig_val]
  constructor
  · intro hx
    obtain ⟨u,_,eq⟩ := mem_map.mp hx
    rcases u with (y | a | b) | s
    · exact Sum.inl.inj eq ▸ y.property
    · exact (Sum.inr_ne_inl eq).elim
    · exact (Sum.inr_ne_inl eq).elim
    · exact (Sum.inr_ne_inl eq).elim
  · exact fun hx => mem_map.mpr ⟨.inl (.inl ⟨x,hx⟩),mem_univ _,rfl⟩

theorem padRegion_unique {i j : ↥C.K} {x : ↥T}
    (hi : x ∈ padRegion C G N d i) (hj : x ∈ padRegion C G N d j) : i = j := by
  obtain ⟨u,_,hu⟩ := mem_map.mp ((mem_padRegion C G i x).mp hi)
  obtain ⟨v,_,hv⟩ := mem_map.mp ((mem_padRegion C G j x).mp hj)
  exact G.padEmbed_sep C.pads N d i j u v (hu.trans hv.symm)

theorem padRegion_disjoint {i j : ↥C.K} (ne : i ≠ j) :
    Disjoint (padRegion C G N d i) (padRegion C G N d j) :=
  disjoint_left.mpr fun _ hi hj => ne (padRegion_unique C G hi hj)

theorem padRegion_ordinary [DecidableEq V] (i : C.K) (fixed : C.pads.opposite i = i) :
    padRegion C G N d i ⊆ Regions.ordinary C G N d := by
  intro x hx
  obtain ⟨u,_,hu⟩ := mem_map.mp ((mem_padRegion C G i x).mp hx)
  have inner : x.val ∈ TotalColoring.Host.inner U univ :=
    (inner_univ_iff _ _).mpr ⟨i,u,hu⟩
  refine (Regions.mem_ordinary C G x).mpr ⟨(mem_live C G N d x).mpr
    ⟨(Stage.mem_live G C.pads).mpr ?_,((C.pad_inner G x.val).mp inner).1⟩,inner⟩
  intro j hj
  have eq := padRegion_unique C G hx ((mem_padRegion C G j x).mpr hj)
  exact eq ▸ fixed

theorem live_cases [DecidableEq V] (x : ↥T) (hx : x ∈ live C G N d) :
    (∃ i : ↥C.K, C.pads.opposite i = i ∧ x ∈ padRegion C G N d i) ∨
    (∃ y, P.exterior y ∧ orig C G N d y = x) := by
  by_cases pad : x ∈ Regions.ordinary C G N d
  · obtain ⟨i,u,eq⟩ := (inner_univ_iff _ _).mp ((Regions.mem_ordinary C G x).mp pad).2
    have mem : x.val ∈ padSet U i := mem_map.mpr ⟨u,mem_univ _,eq⟩
    exact .inl ⟨i,(Stage.mem_live G C.pads).mp ((mem_live C G N d x).mp hx).1 i mem,
      (mem_padRegion C G i x).mpr mem⟩
  obtain ⟨y,rfl,off⟩ := Regions.outside C G x pad
  exact .inr ⟨y,fun i hi => off i ((orig_live_iff C G N d y).mp hx i hi) hi,rfl⟩

variable (Q : G.PadGraphs C.pads N d)

local notation "H" => G.padHost C.pads Q
local notation "M" => expanded C G Q

private theorem raw_virtual {e : (H).EdgeType} (he : e ∈ G.virt C.pads Q) :
    ∃ i : ↥C.K, (H).a e ∈ padSet U i ∧ (H).b e ∈ padSet U i := by
  rcases e with e | e
  · exact (G.virt_left C.pads Q e he).elim
  obtain ⟨i,x,y,a,b,_⟩ := simpleNames_adj (TotalColoring.Host.join U Q) e
  exact ⟨i,mem_map.mpr ⟨x,mem_univ _,a⟩,mem_map.mpr ⟨y,mem_univ _,b⟩⟩

theorem virtual_location (e : (M).EdgeType) (he : e ∈ Regions.virtualNames C G Q) :
    ∃ i : ↥C.K, (M).a e ∈ padRegion C G N d i ∧ (M).b e ∈ padRegion C G N d i := by
  obtain ⟨z,hz,rfl⟩ := (Regions.mem_virtual C G Q e).mp he
  obtain ⟨i,a,b⟩ := raw_virtual C G Q hz
  exact ⟨i,(mem_padRegion C G i _).mpr a,(mem_padRegion C G i _).mpr b⟩

theorem virtual_internal (i : C.K) (x : ↥T) (hx : x ∈ padRegion C G N d i) :
    (M).star (Regions.virtualNames C G Q) x ⊆ (M).inside (padRegion C G N d i) := by
  intro e he
  obtain ⟨mem,inc⟩ := (M).mem_star.mp he
  obtain ⟨j,a,b⟩ := virtual_location C G Q e mem
  have eq : j = i := by
    rcases inc with eq | eq
    · exact padRegion_unique C G (eq ▸ a) hx
    · exact padRegion_unique C G (eq ▸ b) hx
  subst j
  simp only [Graph.inside,mem_filter,mem_univ,true_and]
  exact ⟨a,b⟩

end
end MultiTotal.Contacts
