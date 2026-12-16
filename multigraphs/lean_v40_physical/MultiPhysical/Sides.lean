import MultiPhysical.Pairs
import MultiInputs.Pad
import MultiBalance.StripData

/-! The live vertices are the exterior vertices and the vertices of
ordinary padding blocks. Their projections have singleton fibers and
avoid every paired block. Both sides of each ordinary padding block
can therefore be used as disjoint tests on the projected live set. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Prepare
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E] [DecidableEq V]
    {μ : ℕ} {θ : ℝ} (C : Grouping P J) (G : Graph V E) (N d : ℕ)

def vertices : Finset (V ⊕ C.Aux G N d) := univ.filter (Stage.keepVertex G C.pads)

def live : Finset ↥(vertices C G N d) :=
  univ.filter fun x => x.val ∈ Stage.live G C.pads N d ∧ ¬ C.inside x.val

omit [DecidableEq V] in
theorem mem_vertices (x : V ⊕ C.Aux G N d) :
    x ∈ vertices C G N d ↔ Stage.keepVertex G C.pads x := by
  simp only [vertices,mem_filter,mem_univ,true_and]

theorem mem_live (x : ↥(vertices C G N d)) :
    x ∈ live C G N d ↔ x.val ∈ Stage.live G C.pads N d ∧ ¬ C.inside x.val := by
  simp only [live,mem_filter,mem_univ,true_and]

variable {C G N d} (B : Packing C G μ d θ) (N : ℕ)

theorem iso (x : ↥(vertices C G N d)) (hx : x ∈ live C G N d)
    (y : ↥(vertices C G N d)) (eq : B.project y.val = B.project x.val) : y = x :=
  Subtype.ext (B.isolated ((mem_live C G N d x).mp hx).2 _ eq)

theorem regular (x : ↥(vertices C G N d)) (hx : x ∈ live C G N d) :
    B.ix (B.project x.val) = none := by
  rw [B.outside ((mem_live C G N d x).mp hx).2]
  rfl

variable [DecidableEq (B.Point (C.Aux G N d))]

def sides : Finset (Finset (B.Point (C.Aux G N d))) :=
  let fixed := univ.filter fun i : ↥C.K => C.pads.opposite i = i
  fixed.image (Inputs.left B N) ∪ fixed.image (Inputs.right B N)

theorem mem_sides (T : Finset (B.Point (C.Aux G N d))) :
    T ∈ sides B N ↔ ∃ i : ↥C.K, C.pads.opposite i = i ∧
      (T = Inputs.left B N i ∨ T = Inputs.right B N i) := by
  simp only [sides,mem_union,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact ⟨i,hi,.inl rfl⟩
    · exact ⟨i,hi,.inr rfl⟩
  · rintro ⟨i,hi,rfl | rfl⟩
    · exact .inl ⟨i,hi,rfl⟩
    · exact .inr ⟨i,hi,rfl⟩

theorem left_mem (i : ↥C.K) (hi : C.pads.opposite i = i) :
    Inputs.left B N i ∈ sides B N :=
  (mem_sides B N _).mpr ⟨i,hi,.inl rfl⟩

theorem right_mem (i : ↥C.K) (hi : C.pads.opposite i = i) :
    Inputs.right B N i ∈ sides B N :=
  (mem_sides B N _).mpr ⟨i,hi,.inr rfl⟩

theorem sides_disjoint :
    (sides B N : Set (Finset (B.Point (C.Aux G N d)))).PairwiseDisjoint id := by
  intro S hs T ht ne
  obtain ⟨i,_,rfl | rfl⟩ := (mem_sides B N S).mp hs <;>
    obtain ⟨j,_,rfl | rfl⟩ := (mem_sides B N T).mp ht
  · exact Inputs.sepL B N (fun eq => ne (congrArg (Inputs.left B N) eq))
  · exact Inputs.sep B N i j
  · exact (Inputs.sep B N j i).symm
  · exact Inputs.sepZ B N (fun eq => ne (congrArg (Inputs.right B N) eq))

theorem pad_live (i : ↥C.K) (hi : C.pads.opposite i = i) :
    padSet (padMap B N) i ⊆ (live C G N d).image (fun x => B.project x.val) := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_map.mp hx
  let v := G.padEmbed C.pads N d i u
  have off : ¬ C.inside v :=
    ((C.pad_inner G v).mp ((inner_univ_iff _ _).mpr ⟨i,u,rfl⟩)).1
  have hv : v ∈ Stage.live G C.pads N d := by
    refine (Stage.mem_live G C.pads).mpr ?_
    intro j hj
    obtain ⟨w,_,eq⟩ := mem_map.mp hj
    exact (G.padEmbed_sep C.pads N d j i w u eq).symm ▸ hi
  let a : ↥(vertices C G N d) := ⟨v,(mem_vertices C G N d v).mpr (.inl hv)⟩
  exact mem_image.mpr ⟨a,(mem_live C G N d a).mpr ⟨hv,off⟩,rfl⟩

theorem sides_sub : ∀ T ∈ sides B N,
    T ⊆ (live C G N d).image (fun x => B.project x.val) := by
  intro T ht
  obtain ⟨i,hi,rfl | rfl⟩ := (mem_sides B N T).mp ht
  · exact (Inputs.left_sub B N i).trans (pad_live B N i hi)
  · exact (Inputs.right_sub B N i).trans (pad_live B N i hi)

variable {B N}

theorem Pairs.live_out {D : PairedParts (B.Point (C.Aux G N d))}
    (h : Pairs B (C.Aux G N d) D) :
    ∀ x ∈ (live C G N d).image (fun v => B.project v.val), ∀ T ∈ D.blocks, x ∉ T := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨vis,off⟩ := (mem_live C G N d v).mp hv
  refine h.outside v.val off ?_
  intro i pair y hy eq
  have mem : v.val ∈ padSet (G.padEmbed C.pads N d) i :=
    mem_map.mpr ⟨.inl (.inl ⟨y,hy⟩),mem_univ _,eq.symm⟩
  exact pair (congrArg Subtype.val ((Stage.mem_live G C.pads).mp vis i mem))

end
end MultiTotal.Physical
