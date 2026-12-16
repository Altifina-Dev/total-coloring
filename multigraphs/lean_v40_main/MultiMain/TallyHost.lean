import MultiMain.ActualInput
import MultiMain.Projected

/-! On returning to the padded graph, the old nonvirtual names are
exactly the possible boundary names and the port matching. Every other
name cancels between the two sides, including new virtual edges. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N : ℕ} (Q : G.PadGraphs P N d)
    (C : Finset (G.padHost P Q).EdgeType) (J : SimpleGraph (G.PadVertex P N d))
    [DecidableRel J.Adj]

abbrev onHost := ((G.padHost P Q).spanning C).overlay (simpleNames J)

def baseNames : Finset (↥C ⊕ J.edgeSet) :=
  univ.filter (fun e => ∃ t : ↥C, e = Sum.inl t ∧ t.val.isLeft)

theorem base_mem {e : ↥C ⊕ J.edgeSet} :
    e ∈ baseNames G P Q C J ↔ ∃ t : ↥C, e = Sum.inl t ∧ t.val.isLeft := by
  simp only [baseNames,mem_filter,mem_univ,true_and]

omit [Fintype V] [Fintype I] in
private theorem side_at {x : G.PadVertex P N d} {j : I} {b : Bool}
    (h : x ∈ padSide (G.padEmbed P N d) (j,b)) (i : I) (c : Bool) :
    x ∈ padSide (G.padEmbed P N d) (i,c) ↔ (j,b) = (i,c) := by
  refine ⟨fun h' => Classical.byContradiction fun ne => disjoint_left.mp
    (padSides_disjoint _ (G.padEmbed_sep P N d) ne) h h',?_⟩
  rintro eq
  exact eq ▸ h

theorem virtual_opposite (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (safe : ∀ x y, J.Adj x y → NewPair ((G.padHost P Q).view univ)
       (side G P N d true) (side G P N d false) x y)
    (S : Finset (↥C ⊕ J.edgeSet)) (i : I) :
    Opposite (onHost G P Q C J) S (baseNames G P Q C J)
      (padSide (G.padEmbed P N d) (i,true)) (padSide (G.padEmbed P N d) (i,false)) := by
  rintro (t | e) _ off
  · have op := padded_opposite (G.padEmbed P N d) (G.nonvirtual P N d) Q
      (G.padEmbed_sep P N d) pads i (D := univ) (B := univ.filter (fun e => e.isLeft))
      (fun e he hl => mem_filter.mpr ⟨he,hl⟩)
    exact op t.val (mem_univ _) (fun h => off ((base_mem G P Q C J).mpr
      ⟨t,rfl,(mem_filter.mp h).2⟩))
  · obtain ⟨k,h⟩ := (safe _ _ (simpleNames_adj J e)).2
    let x := (simpleNames J).a e
    let y := (simpleNames J).b e
    let A := G.padEmbed P N d
    change (x ∈ padSide A (i,true) ↔ y ∈ padSide A (i,false)) ∧
      (x ∈ padSide A (i,false) ↔ y ∈ padSide A (i,true))
    rcases h with ⟨tx,fy⟩ | ⟨ty,fx⟩
    · simp [side_at G P tx,side_at G P fy,x,y,A]
    · simp [side_at G P ty,side_at G P fx,x,y,A]

omit [DecidableRel J.Adj] in
theorem base_degree (S : Finset (↥C ⊕ J.edgeSet))
    (old : ∀ e ∈ S, ∃ t : ↥C, e = Sum.inl t ∧ t.val.isLeft) (x : G.PadVertex P N d) :
    ((onHost G P Q C J).star S x).card ≤ (G.nonvirtual P N d).deg x := by
  let g : (↥C ⊕ J.edgeSet) → (G.padHost P Q).EdgeType ⊕ J.edgeSet :=
    Sum.map Subtype.val id
  let A : Finset (↥C ⊕ J.edgeSet) := (onHost G P Q C J).star S x
  let h : (G.nonvirtual P N d).EdgeType ↪ ((G.padHost P Q).EdgeType ⊕ J.edgeSet) :=
    Function.Embedding.inl.trans Function.Embedding.inl
  have sub : A.image g ⊆ ((G.nonvirtual P N d).star univ x).map h := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨t,rfl,cl⟩ := old e (mem_filter.mp he).1
    obtain ⟨e,mem⟩ := t
    rcases e with e | e
    · exact mem_map.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,rfl⟩
    · cases cl
  have inj : Function.Injective g := fun u v eq => by
    cases u <;> cases v <;> simp [g] at eq ⊢
    all_goals exact eq
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_map] at le
  exact le

end
end MultiTotal.Stage
