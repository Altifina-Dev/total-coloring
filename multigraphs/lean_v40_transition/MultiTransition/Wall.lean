import MultiFactors.Cell

/-! A union of cells can be tested component by component. Use
adjacency of the entire graph, so the same separation works for
initial edges, retained factors and selected matchings. -/

namespace MultiTotal.Transition

open Finset Division
open scoped Classical
noncomputable section

variable {V E J : Type} {G : Graph V E} {p : ℕ} (P : Plan G J p)

def meets (I : Finset J) (x : V) := ∃ i ∈ I, P.cell x = some i

def linked (U W : Finset J) :=
  ∃ e, (meets P U (G.a e) ∧ meets P W (G.b e)) ∨
    (meets P U (G.b e) ∧ meets P W (G.a e))

def boundary (A : Finset E) (I : Finset J) :=
  A.filter fun e => P.realEdge e ∧ ¬ (meets P I (G.a e) ↔ meets P I (G.b e))

theorem boundary_eq (A : Finset E) (I : Finset J) : ((boundary P A I).card:ℝ) = P.wall A I := by
  unfold Plan.wall
  refine congrArg (fun S : Finset E => (S.card:ℝ)) ?_
  ext e
  unfold boundary
  rw [mem_filter,mem_filter]
  rfl

theorem boundary_inter [DecidableEq E] {A B : Finset E} (h : B ⊆ A) (I : Finset J) :
    boundary P A I ∩ B = boundary P B I := by
  ext e
  simp only [boundary,mem_inter,mem_filter]
  exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨h a.1,a.2⟩,a.1⟩⟩

theorem wall_sub [DecidableEq E] {A B : Finset E} (h : B ⊆ A) (I : Finset J) :
    P.wall (A \ B) I = P.wall A I - P.wall B I := by
  have eq : boundary P (A \ B) I = boundary P A I \ boundary P B I := by
    ext e
    simp only [boundary,mem_filter,mem_sdiff]
    tauto
  have sub : boundary P B I ⊆ boundary P A I := filter_subset_filter _ h
  simp only [← boundary_eq,eq,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]

variable [DecidableEq J]

def Joined (I : Finset J) := ∀ U W : Finset J, U.Nonempty → W.Nonempty →
  Disjoint U W → U ∪ W = I → linked P U W

private theorem meets_union (U W : Finset J) (x : V) :
    meets P (U ∪ W) x ↔ meets P U x ∨ meets P W x := by
  simp only [meets,mem_union,or_and_right,exists_or]

omit [DecidableEq J] in
private theorem separate {U W : Finset J} (h : Disjoint U W) (x : V) :
    ¬ (meets P U x ∧ meets P W x) := by
  rintro ⟨⟨i,hi,eq⟩,j,hj,ej⟩
  exact disjoint_left.mp h hi (Option.some.inj (ej.symm.trans eq) ▸ hj)

theorem wall_add (A : Finset E) {U W : Finset J} (dis : Disjoint U W) (no : ¬ linked P U W) :
    P.wall A (U ∪ W) = P.wall A U + P.wall A W := by
  have free (e : E) : ¬ ((meets P U (G.a e) ∧ meets P W (G.b e)) ∨
      (meets P U (G.b e) ∧ meets P W (G.a e))) := fun h => no ⟨e,h⟩
  have eq : boundary P A (U ∪ W) = boundary P A U ∪ boundary P A W := by
    ext e
    have := free e
    have left := separate P dis (G.a e)
    have right := separate P dis (G.b e)
    simp only [boundary,mem_filter,mem_union,meets_union]
    tauto
  have apart : Disjoint (boundary P A U) (boundary P A W) := by
    refine disjoint_left.mpr ?_
    intro e ha hb
    have := free e
    have left := separate P dis (G.a e)
    have right := separate P dis (G.b e)
    simp only [boundary,mem_filter] at ha hb
    tauto
  rw [← boundary_eq,eq,card_union_of_disjoint apart,Nat.cast_add,boundary_eq,boundary_eq]

end
end MultiTotal.Transition
