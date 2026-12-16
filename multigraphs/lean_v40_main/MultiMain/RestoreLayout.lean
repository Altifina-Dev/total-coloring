import MultiStages.LiftLayers
import MultiTotalNext.PadPrune

/-! Geometric inputs for the last step of protection. The two copies
of a block in odd degree are tested separately. Vertical joining edges
are excluded from the virtual names available for pruning. -/

namespace MultiTotal.Protect

open Finset Factor
open scoped Classical
noncomputable section

variable {V E I B : Type} {G : Graph V E} {D : PadLayout G B}
    {F : Finset E} {H L : Finset V} {S : I → Finset V}

structure RestoreLayout (D : PadLayout G B) (F : Finset E) (H L : Finset V)
    (S : I → Finset V) : Prop where
  src : L ⊆ D.long
  away : Disjoint H D.short
  low : Disjoint L D.short
  safe : ∀ x ∈ D.short, G.star F x = ∅
  virtual : ∀ e ∈ F, ¬ D.virtualEdge e
  together : ∀ x ∈ L, ∃ i, ∀ y ∈ L, D.block y = D.block x → y ∈ S i

theorem RestoreLayout.untouched (r : RestoreLayout D F H L S) (W : Finset E)
    (x : V) (hx : x ∈ D.short) : x ∉ L ∧ lost G W F x = 0 := by
  refine ⟨disjoint_right.mp r.low hx, card_eq_zero.mpr ?_⟩
  have sub : G.star (W ∩ F) x ⊆ G.star F x := filter_subset_filter _ inter_subset_right
  rw [r.safe x hx] at sub
  exact subset_empty.mp sub

theorem RestoreLayout.keep (r : RestoreLayout D F H L S) (W : Finset E) :
    W.filter D.virtualEdge ⊆ W \ F := by
  intro e he
  obtain ⟨hw,hv⟩ := mem_filter.mp he
  exact mem_sdiff.mpr ⟨hw,fun hf => r.virtual e hf hv⟩

theorem RestoreLayout.doubled (r : RestoreLayout D F H L S) :
    RestoreLayout D.doubled (layerEdges (fun _ => F)) (H ×ˢ univ) (L ×ˢ univ)
      (fun b : Bool × I => S b.2 ×ˢ {b.1}) := by
  constructor
  · intro x hx
    exact mem_product.mpr ⟨r.src (mem_product.mp hx).1,mem_univ _⟩
  · exact disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp r.away (mem_product.mp hx).1 (mem_product.mp hy).1
  · exact disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp r.low (mem_product.mp hx).1 (mem_product.mp hy).1
  · rintro ⟨x,i⟩ hx
    rw [star_layerEdges, r.safe x (mem_product.mp hx).1, map_empty]
  · rintro (⟨e,i⟩ | x) he
    · exact r.virtual e (mem_layerEdges.mp he)
    · exact (join_notMem_layerEdges _ x he).elim
  · rintro ⟨x,i⟩ hx
    obtain ⟨b,hb⟩ := r.together x (mem_product.mp hx).1
    refine ⟨(i,b), ?_⟩
    rintro ⟨y,j⟩ hy eq
    exact mem_product.mpr ⟨hb y (mem_product.mp hy).1 (congrArg Prod.snd eq),
      mem_singleton.mpr (congrArg Prod.fst eq)⟩

variable [Fintype E] [DecidableEq E] [DecidableEq V]

theorem doubled_virtual (D : PadLayout G B) (W : Finset (DoubleEdge V E)) :
    W.filter D.doubled.virtualEdge =
      layerEdges (fun i => (layerPart W i).filter D.virtualEdge) := by
  ext e
  rw [mem_filter]
  rcases e with ⟨e,i⟩ | x <;> simp [PadLayout.doubled, layerPart]

theorem doubled_virtual_degree (D : PadLayout G B) (W : Finset (DoubleEdge V E))
    (x : V) (i : Bool) :
    ((doubleHost G).star (W.filter D.doubled.virtualEdge) (x,i)).card =
      (G.star ((layerPart W i).filter D.virtualEdge) x).card := by
  rw [doubled_virtual, card_star_layerEdges]

end
end MultiTotal.Protect
