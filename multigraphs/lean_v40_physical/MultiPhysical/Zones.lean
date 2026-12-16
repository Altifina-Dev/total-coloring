import MultiPhysical.Sides
import MultiInputs.Paired
import MultiStep.Completion

/-! The mixed cores comprise all grouped cores and one orientation
of each ungrouped bipartite core. Their shores use original vertices
only. A remaining padding vertex belongs to the live set. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} (C : Grouping P J)

abbrev Rep := {i : ↥C.K // Fintype.equivFin ↥C.K i < Fintype.equivFin ↥C.K (C.pads.opposite i)}
abbrev Core := J ⊕ Rep C

theorem Rep.paired {C : Grouping P J} (i : Rep C) : P.opposite i.val.val ≠ i.val.val := by
  intro eq
  have h : C.pads.opposite i.val = i.val := Subtype.ext eq
  exact (ne_of_lt i.property) (congrArg (Fintype.equivFin ↥C.K) h.symm)

theorem Rep.apart {C : Grouping P J} (i j : Rep C) : i.val.val ≠ P.opposite j.val.val := by
  intro eq
  have h : i.val = C.pads.opposite j.val := Subtype.ext eq
  have lt := i.property
  rw [h,C.pads.inv] at lt
  exact lt_asymm lt j.property

theorem oriented (i : Inputs.Paired C) :
    ∃ j : Rep C, i.val = j.val ∨ i.val = C.pads.opposite j.val := by
  let rank := Fintype.equivFin ↥C.K
  rcases lt_or_gt_of_ne (show rank i.val ≠ rank (C.pads.opposite i.val) from
    fun eq => i.property (rank.injective eq.symm)) with lt | gt
  · exact ⟨⟨i.val,lt⟩,.inl rfl⟩
  · exact ⟨⟨C.pads.opposite i.val,by rw [C.pads.inv]; exact gt⟩,.inr (C.pads.inv i.val).symm⟩

/-- Only the ungrouped ordinary parts are left out of the mixed cores. -/
def mixed : Grouping P (Core C) where
  K := C.K.filter fun i => P.opposite i = i
  opp := by
    intro i hi
    rw [(mem_filter.mp hi).2]
    exact hi
  head := Sum.elim C.head (fun i => i.val.val)
  free := by
    rintro (j | i) h
    · exact C.free j (mem_filter.mp h).1
    · exact i.paired (mem_filter.mp h).2
  cover := by
    intro i hi
    by_cases mem : i ∈ C.K
    · have pair : C.pads.opposite ⟨i,mem⟩ ≠ ⟨i,mem⟩ :=
        fun eq => hi (mem_filter.mpr ⟨mem,congrArg Subtype.val eq⟩)
      obtain ⟨j,hj⟩ := oriented C ⟨⟨i,mem⟩,pair⟩
      exact ⟨.inr j,hj.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
    obtain ⟨j,hj⟩ := C.cover i mem
    exact ⟨.inl j,hj⟩
  separate := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (C.separate i j h)
    · apply (C.free i _).elim
      rcases h with eq | eq
      · change C.head i = j.val.val at eq
        exact eq.symm ▸ j.val.property
      · change C.head i = P.opposite j.val.val at eq
        exact eq.symm ▸ C.opp _ j.val.property
    · apply (C.free j _).elim
      rcases h with eq | eq
      · change i.val.val = C.head j at eq
        exact eq ▸ i.val.property
      · have mem := C.opp _ i.val.property
        change i.val.val = P.opposite (C.head j) at eq
        rwa [eq,P.inv] at mem
    · rcases h with eq | eq
      · exact congrArg Sum.inr (Subtype.ext (Subtype.ext eq))
      · exact (i.apart j eq).elim

def lhs : Core C → Finset V := Sum.elim C.L (fun i => P.part i.val.val)
def rhs : Core C → Finset V := Sum.elim C.R (fun i => P.part (P.opposite i.val.val))

theorem lhs_eq (i : Core C) : lhs C i = (mixed C).L i := by cases i <;> rfl

theorem rhs_eq (i : Core C) : rhs C i = (mixed C).R i := by
  cases i with
  | inl => rfl
  | inr j =>
    rw [Grouping.R,ite_eq_right (show P.opposite ((mixed C).head (.inr j)) ≠
      (mixed C).head (.inr j) from j.paired)]
    rfl

variable [Fintype V] [Fintype E] (G : Graph V E) (N d : ℕ)

def orig : V ↪ ↥(vertices C G N d) where
  toFun x := ⟨.inl x,(mem_vertices C G N d _).mpr (.inr rfl)⟩
  inj' _ _ eq := Sum.inl.inj (congrArg Subtype.val eq)

@[simp] theorem orig_val (x : V) : (orig C G N d x).val = .inl x := rfl

def A (i : Core C) := (lhs C i).map (orig C G N d)
def B (i : Core C) := (rhs C i).map (orig C G N d)

theorem mem_A (i : Core C) (x : ↥(vertices C G N d)) :
    x ∈ A C G N d i ↔ ∃ y ∈ lhs C i, x.val = .inl y := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,eq⟩
    exact mem_map.mpr ⟨y,hy,Subtype.ext eq.symm⟩

theorem mem_B (i : Core C) (x : ↥(vertices C G N d)) :
    x ∈ B C G N d i ↔ ∃ y ∈ rhs C i, x.val = .inl y := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,eq⟩
    exact mem_map.mpr ⟨y,hy,Subtype.ext eq.symm⟩

theorem occurs (i : I) (hi : i ∉ C.K ∨ P.opposite i ≠ i) :
    ∃ k, (P.part i).map (orig C G N d) = A C G N d k ∨
      (P.part i).map (orig C G N d) = B C G N d k := by
  have out : i ∉ (mixed C).K := by
    intro mem
    obtain ⟨inside,fixed⟩ := mem_filter.mp mem
    exact hi.elim (fun h => h inside) (fun h => h fixed)
  obtain ⟨k,hk⟩ := (mixed C).cover i out
  refine ⟨k,?_⟩
  rw [A,B,lhs_eq,rhs_eq,Grouping.L,Grouping.R]
  rcases hk with rfl | rfl
  · exact .inl rfl
  split
  next eq => exact .inl (by rw [eq])
  next => exact .inr rfl

variable [DecidableEq V]

theorem orig_live_iff (x : V) :
    orig C G N d x ∈ live C G N d ↔ ∀ i, x ∈ P.part i → i ∈ (mixed C).K := by
  rw [mem_live,orig_val]
  constructor
  · rintro ⟨vis,off⟩ i hx
    have mem : i ∈ C.K := by_contra fun out => C.inactive off x rfl i out hx
    let j : ↥C.K := ⟨i,mem⟩
    have block : Sum.inl x ∈ padSet (G.padEmbed C.pads N d) j :=
      mem_map.mpr ⟨.inl (.inl ⟨x,hx⟩),mem_univ _,rfl⟩
    exact mem_filter.mpr ⟨mem,congrArg Subtype.val ((Stage.mem_live G C.pads).mp vis j block)⟩
  · intro ok
    refine ⟨(Stage.mem_live G C.pads).mpr ?_,?_⟩
    · intro j hj
      have hy : x ∈ P.part j.val := (Protect.block_iff G C.pads N d x j).mp
        ((Protect.block_pad G C.pads _ j).mp hj)
      exact Subtype.ext (mem_filter.mp (ok j.val hy)).2
    · rintro ⟨j,y,hy,eq⟩
      obtain ⟨i,out,mem⟩ := C.index hy
      exact out (mem_filter.mp (ok i ((Sum.inl.inj eq).symm ▸ mem))).1

theorem exterior_live (x : V) (hx : P.exterior x) : orig C G N d x ∈ live C G N d :=
  (orig_live_iff C G N d x).mpr fun i hi => (hx i hi).elim

variable [DecidableEq ↥(vertices C G N d)]

theorem union_eq (i : Core C) :
    A C G N d i ∪ B C G N d i = ((mixed C).body i).map (orig C G N d) := by
  rw [A,B,lhs_eq,rhs_eq,Grouping.body,map_union]

theorem zones : Walk.Zones (A C G N d) (B C G N d) (live C G N d) := by
  constructor
  · intro i
    rw [A,B,lhs_eq,rhs_eq]
    exact (disjoint_map _).mpr ((mixed C).disjoint i)
  · intro i j ne
    rw [union_eq,union_eq]
    exact (disjoint_map _).mpr (disjoint_left.mpr fun _ a b => ne ((mixed C).unique a b))
  · rintro ⟨x | a,hx⟩ out
    · have off := mt (orig_live_iff C G N d x).mpr out
      push Not at off
      obtain ⟨i,hi,mem⟩ := off
      obtain ⟨j,hj⟩ := (mixed C).small_index hi mem
      refine ⟨j,?_⟩
      rw [union_eq]
      exact mem_map.mpr ⟨x,hj,rfl⟩
    · apply (out _).elim
      refine (mem_live C G N d _).mpr ⟨?_,?_⟩
      · exact ((mem_vertices C G N d _).mp hx).resolve_right (by simp)
      rintro ⟨_,_,_,eq⟩
      contradiction
  · intro x hx i
    rw [union_eq]
    intro hit
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hit
    obtain ⟨k,off,mem⟩ := (mixed C).index hy
    exact off ((orig_live_iff C G N d y).mp hx k mem)

end
end MultiTotal.Physical
