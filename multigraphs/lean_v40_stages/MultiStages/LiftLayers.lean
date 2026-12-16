import MultiTotalNext.PadLayers
import MultiTotalNext.PruneMove

/-! In the odd-degree host the two reserve selections need not agree.
Embed each selection in its own layer. Joining edges can occur in either
factor, but are never protected or moved. -/

namespace MultiTotal.Protect

open Finset Factor Replacements
open scoped Classical
noncomputable section

variable {V E I : Type} {H L : Finset V}

def layerEdges (F : Bool → Finset E) : Finset (DoubleEdge V E) :=
  univ.biUnion fun i => (F i).map (inLayer i)

def layerMoves (A : Bool → ↥H → Finset E)
    (x : ↥(H ×ˢ (univ : Finset Bool))) : Finset (DoubleEdge V E) :=
  (A x.val.2 ⟨x.val.1, (mem_product.mp x.property).1⟩).map (inLayer x.val.2)

@[simp] theorem mem_layerEdges {F : Bool → Finset E} {e : E} {i : Bool} :
    (Sum.inl (e,i) : DoubleEdge V E) ∈ layerEdges F ↔ e ∈ F i := by
  cases i <;> simp [layerEdges, inLayer_apply]

@[simp] theorem join_notMem_layerEdges (F : Bool → Finset E) (x : V) :
    (Sum.inr x : DoubleEdge V E) ∉ layerEdges F := by
  simp [layerEdges, inLayer_apply]

theorem star_layerEdges (G : Graph V E) (F : Bool → Finset E) (x : V) (i : Bool) :
    (doubleHost G).star (layerEdges F) (x,i) =
      (G.star (F i) x).map (inLayer i) := by
  ext e
  rcases e with ⟨e,j⟩ | y
  · by_cases eq : j = i
    · subst j
      simp [inLayer_apply, inc_layer]
    · simp [inLayer_apply, inc_layer, eq, Ne.symm eq]
  · simp [inLayer_apply]

theorem card_star_layerEdges (G : Graph V E) (F : Bool → Finset E) (x : V) (i : Bool) :
    ((doubleHost G).star (layerEdges F) (x,i)).card = (G.star (F i) x).card := by
  rw [star_layerEdges, card_map]

private theorem incoming_iff {e : E} {A : ↥H → Finset E} :
    e ∈ incoming H A ↔ ∃ x, e ∈ A x := by simp [incoming]

private theorem available_iff {G : Graph V E} {R F : Finset E} {x : H} {e : E} :
    e ∈ available G R F H L x ↔
      e ∈ R ∧ e ∉ F ∧ G.Inc x.val e ∧ G.other x.val e ∈ L := by
  simp [available, and_assoc]

theorem incoming_layerMoves (A : Bool → ↥H → Finset E) :
    incoming (H ×ˢ univ) (layerMoves A) =
      layerEdges (fun i => incoming H (A i)) := by
  ext e
  constructor
  · intro he
    obtain ⟨⟨⟨x,i⟩,hx⟩,hit⟩ := incoming_iff.mp he
    obtain ⟨e,hname,rfl⟩ := mem_map.mp hit
    rw [inLayer_apply, mem_layerEdges]
    exact incoming_iff.mpr ⟨⟨x,(mem_product.mp hx).1⟩,hname⟩
  · intro he
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp he
    obtain ⟨e,hname,rfl⟩ := mem_map.mp hit
    obtain ⟨x,hx⟩ := incoming_iff.mp hname
    exact incoming_iff.mpr ⟨⟨(x.val,i), mem_product.mpr ⟨x.property,mem_univ _⟩⟩,
      mem_map.mpr ⟨e,hx,rfl⟩⟩

theorem receipts_layerMoves (G : Graph V E) (L : Finset V) (A : Bool → ↥H → Finset E)
    (x : V) (i : Bool) :
    receipts (doubleHost G) (H ×ˢ univ) (L ×ˢ univ) (layerMoves A) (x,i) =
      receipts G H L (A i) x := by
  unfold receipts
  rw [incoming_layerMoves, card_star_layerEdges]
  simp

theorem load_layerMoves [Fintype V] (G : Graph V E) (L : Finset V)
    (A : Bool → ↥H → Finset E) (block : V → I) (i : Bool) (b : I) :
    load (receipts (doubleHost G) (H ×ˢ univ) (L ×ˢ univ) (layerMoves A))
      (fun x => (x.2, block x.1)) (i,b) =
      load (receipts G H L (A i)) block b := by
  unfold load
  symm
  apply sum_bij (fun x _ => (x,i))
  · intro x hx
    simpa using hx
  · intro x _ y _ eq
    exact congrArg Prod.fst eq
  · rintro ⟨x,j⟩ hx
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hx
    exact ⟨x, mem_filter.mpr ⟨mem_univ _,hx.2⟩, Prod.ext rfl hx.1.symm⟩
  · intro x _
    exact (receipts_layerMoves G L A x i).symm

private theorem lost_eq_card (G : Graph V E) (W F U : Finset E) (x : V)
    (hu : ∀ e, e ∈ U ↔ e ∈ W ∧ e ∈ F) :
    lost G W F x = (G.star U x).card := by
  rw [show U = W ∩ F by ext; simp [hu]]
  rfl

variable [Fintype E] [DecidableEq E] [DecidableEq V]

theorem layerPart_layerEdges (F : Bool → Finset E) (i : Bool) :
    layerPart (layerEdges (V := V) F) i = F i := by
  ext e
  simp [layerPart]

theorem inter_layerEdges (W : Finset (DoubleEdge V E)) (F : Bool → Finset E) :
    W ∩ layerEdges F = layerEdges (fun i => layerPart W i ∩ F i) := by
  ext e
  rcases e with ⟨e,i⟩ | x <;> simp [layerPart]

theorem lost_layerEdges (G : Graph V E) (W : Finset (DoubleEdge V E))
    (F : Bool → Finset E) (x : V) (i : Bool) :
    lost (doubleHost G) W (layerEdges F) (x,i) = lost G (layerPart W i) (F i) x := by
  let U := fun j => layerPart W j ∩ F j
  have eq := lost_eq_card (doubleHost G) W (layerEdges F) (layerEdges U) (x,i)
    (by intro e; rw [show layerEdges U = W ∩ layerEdges F from
      (inter_layerEdges W F).symm, mem_inter])
  rw [eq, card_star_layerEdges]
  exact (lost_eq_card G _ _ _ _ (by intro e; simp [U])).symm

theorem layerEdges_keep {W : Finset (DoubleEdge V E)} {F Z : Bool → Finset E}
    (keep : ∀ i, Z i ⊆ layerPart W i \ F i) :
    layerEdges Z ⊆ W \ layerEdges F := by
  rintro (⟨e,i⟩ | x) h
  · obtain ⟨hw,hf⟩ := mem_sdiff.mp (keep i (mem_layerEdges.mp h))
    exact mem_sdiff.mpr ⟨(mem_filter.mp hw).2,fun he => hf (mem_layerEdges.mp he)⟩
  · exact (join_notMem_layerEdges Z x h).elim

theorem lift_replacements {G : Graph V E} {W R : Finset (DoubleEdge V E)}
    {F : Bool → Finset E} {A : Bool → ↥H → Finset E}
    (dis : Disjoint W R)
    (h : ∀ i, Replacements G (layerPart W i) (layerPart R i) (F i) H L (A i)) :
    Replacements (doubleHost G) W R (layerEdges F) (H ×ˢ univ) (L ×ˢ univ)
      (layerMoves A) := by
  refine ⟨dis, disjoint_left.mpr ?_, ?_⟩
  · intro x hx hy
    exact disjoint_left.mp (h false).status (mem_product.mp hx).1 (mem_product.mp hy).1
  · rintro ⟨⟨x,i⟩,hx⟩
    let y : H := ⟨x,(mem_product.mp hx).1⟩
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨e,hname,rfl⟩ := mem_map.mp he
      obtain ⟨hr,hf,inc,ho⟩ := available_iff.mp (((h i).choice y).1 hname)
      have other : (doubleHost G).other (x,i) (.inl (e,i)) = (G.other x e,i) := by
        by_cases eq : G.a e = x <;> simp [Graph.other, doubleHost, eq]
      refine available_iff.mpr ⟨(mem_filter.mp hr).2,?_,
        (inc_layer G x i i e).mpr ⟨inc,rfl⟩,?_⟩
      · exact fun hit => hf (mem_layerEdges.mp hit)
      · change (doubleHost G).other (x,i) (.inl (e,i)) ∈ L ×ˢ univ
        rw [other]
        exact mem_product.mpr ⟨ho,mem_univ _⟩
    · change ((A i y).map (inLayer (V := V) i)).card = lost _ _ _ (x,i)
      rw [card_map, lost_layerEdges]
      exact ((h i).choice y).2

end
end MultiTotal.Protect
