import MultiPhysical.Start

/-! The projected live vertices of an expanded neighborhood lie in
one compressed neighborhood. For an original part they lie on the
long side of an ordinary padding block, or the live set misses the
part altogether. -/

namespace MultiTotal.Tests

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

private theorem view_bundle {V E : Type} [Fintype E] [DecidableEq E] (G : Graph V E)
    (R : Finset E) (x y : V) (a : (G.view R).Adj x y) : (R ∩ G.bundle x y).Nonempty := by
  have ne := a.ne
  obtain ⟨e,he,h⟩ := a
  refine ⟨e,mem_inter.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,ne,?_⟩⟩⟩
  rcases h with ⟨l,r⟩ | ⟨l,r⟩
  · exact ⟨.inl l,.inr r⟩
  · exact ⟨.inr r,.inl l⟩

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [Fintype J] {μ d N : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)
    (reg : ∀ x, (G.padHost C.pads Q).deg x = d)

local notation "T" => vertices C G N d
local notation "S" => live C G N d
local notation "f" => (fun x : ↥(vertices C G N d) => B.project (Subtype.val x))
local notation "D" => Support.graph (C.support G Q reg) B
local notation "W" => GroupBalance.watch D (Finset.image f S) (sides B N)
local notation "M" => expanded C G Q
local notation "H" => reserved C G Q univ

theorem watch_neighborhood [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (x : ↥T) :
    ∃ X ∈ insert ∅ W, ∃ X' ∈ insert ∅ W,
      ((((M).view H).neighborFinset x) ∩ S).image f ⊆ X ∪ X' := by
  have links (x y : ↥T) (_ : y ∈ S) :
      (H ∩ (M).bundle x y).Nonempty → ((D).view univ).Adj (f x) (f y) :=
    reserve_contact G (activeGraph C G Q) T (orig C G N d) D B.project
      (fun _ => rfl) (fun _ => rfl) univ x y
  obtain ⟨X,hX,sub⟩ := Physical.adj («f» := f) (J := D)
    (G₀ := M) (R₀ := H) (live := S) (sides B N) links x
  refine ⟨X,hX,∅,mem_insert_self _ _,?_⟩
  intro z hz
  obtain ⟨y,mem,rfl⟩ := mem_image.mp hz
  obtain ⟨near,hy⟩ := mem_inter.mp mem
  exact mem_union_left _ (sub y hy
    (view_bundle M H x y ((SimpleGraph.mem_neighborFinset _ _ _).mp near)))

theorem watch_part (i : I) :
    ∃ X ∈ insert ∅ W, ∃ X' ∈ insert ∅ W,
      (((P.part i).map (orig C G N d)) ∩ S).image f ⊆ X ∪ X' := by
  by_cases fixed : i ∈ (mixed C).K
  · let j : ↥C.K := ⟨i,(mem_filter.mp fixed).1⟩
    have same : C.pads.opposite j = j := Subtype.ext (mem_filter.mp fixed).2
    have side := GroupBalance.watch_side D ((S).image f) (sides B N) (left_mem B N j same)
    refine ⟨_,mem_insert_of_mem side,∅,mem_insert_self _ _,?_⟩
    intro z hz
    obtain ⟨x,mem,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp (mem_inter.mp mem).1
    exact mem_union_left _ (mem_map.mpr
      ⟨.inl (.inl ⟨y,hy⟩),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩)
  · refine ⟨∅,mem_insert_self _ _,∅,mem_insert_self _ _,?_⟩
    intro z hz
    obtain ⟨x,mem,rfl⟩ := mem_image.mp hz
    obtain ⟨hit,hx⟩ := mem_inter.mp mem
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hit
    exact (fixed ((orig_live_iff C G N d y).mp hx i hy)).elim

end
end MultiTotal.Tests
