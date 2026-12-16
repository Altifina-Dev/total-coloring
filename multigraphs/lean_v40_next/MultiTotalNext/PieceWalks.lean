import MultiTotalNext.Piece
import MultiTotalNext.FirstWalks

/-! Lifting all walks of a typed core to its original edge names.
Adapted from the injective-walk lemma of V64Cores in Overfull,
commit 318aa42fafb03caed4bfacd8c680791283c40fe3. -/

namespace MultiTotal.Graph.Piece

open Finset SimpleGraph Overfull.Partition Overfull.DoubleCover
open scoped Classical
noncomputable section

/-- Walks map injectively along an injective graph homomorphism. -/
private theorem walk_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    {G : SimpleGraph A} {H : SimpleGraph B} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (f : G →g H) (inj : Function.Injective f) (n : ℕ) (u v : A) :
    (G.finsetWalkLength n u v).card ≤ (H.finsetWalkLength n (f u) (f v)).card := by
  rw [← G.card_set_walk_length_eq,← H.card_set_walk_length_eq]
  let g (p : {p : G.Walk u v // p.length = n}) : {p : H.Walk (f u) (f v) // p.length = n} :=
    ⟨p.val.map f,(p.val.length_map f).trans p.property⟩
  apply Fintype.card_le_of_injective g
  intro p q eq
  apply Subtype.ext
  exact SimpleGraph.Walk.map_injective_of_injective inj u v (congrArg Subtype.val eq)

variable {V E : Type} [Fintype E] {G : Graph V E} {q D n N J : ℕ}
    {α : ℕ → ℝ} {S : Finset V} (C : G.Piece D n N J α S) (R : RetainedCore G q)

def layer (b : Bool) := shore (C.W : Set (C.U × Bool)) b

theorem mem_side_of_layer (b : Bool) {x : C.U} (h : x ∈ C.layer b) : x.val ∈ C.side b :=
  mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem side_preimage (b : Bool) {x : V} (h : x ∈ C.side b) :
    ∃ z : C.layer b, z.val.val = x := by
  obtain ⟨u,hu,rfl⟩ := mem_map.mp h
  exact ⟨⟨u,(mem_filter.mp hu).2⟩,rfl⟩

private theorem mem_bundle {x y : V} {e : E} :
    e ∈ G.bundle x y ↔ x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by
  rw [Graph.bundle,mem_filter,and_iff_right (mem_univ _)]

private theorem link (keep : R.edges = G.across (C.side false) (C.side true))
    {u v : C.U} {x y : R.vertices} (hx : x.val = u.val) (hy : y.val = v.val)
    (hu : u ∈ C.layer false) (hv : v ∈ C.layer true) (h : C.H.Adj u v) :
    R.graph.support.Adj x y := by
  obtain ⟨e,he⟩ := card_pos.mp (C.typed.supported u v h)
  obtain ⟨_,ne,ex,ey⟩ := mem_filter.mp he
  have l := C.mem_side_of_layer _ hu
  have r := C.mem_side_of_layer _ hv
  have hit : e ∈ R.edges := by
    rw [keep]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    grind [Inc]
  rw [← hx, ← hy] at ne
  rw [← hx] at ex
  rw [← hy] at ey
  exact ⟨⟨e,hit⟩,mem_bundle.mpr ⟨fun eq => ne (congrArg Subtype.val eq),
    (R.inc_iff _ _).mpr ex,(R.inc_iff _ _).mpr ey⟩⟩

/-- Count named walks with prescribed endpoints. Traversing the opposite
direction gives the other orientation of a bipartite core. -/
theorem named_walks (vertices : R.vertices = S)
    (keep : R.edges = G.across (C.side false) (C.side true))
    (x y : R.vertices) (hx : x.val ∈ C.side false) (hy : y.val ∈ C.side true) :
    (C.m:ℝ)^(C.L-1)/C.j ≤ R.graph.namedWalkCount C.L x y := by
  obtain ⟨u,ux⟩ := C.side_preimage false hx
  obtain ⟨v,vy⟩ := C.side_preimage true hy
  have inR (b : Bool) {z : C.U} (hz : z ∈ C.layer b) : z.val ∈ R.vertices :=
    vertices.symm ▸ C.sub b (C.mem_side_of_layer b hz)
  apply C.walk_scale.trans
  apply le_trans _ (Nat.cast_le.mpr (R.graph.support_walks_le C.L x y))
  rcases C.typed.shape with fixed | apart
  · have eq : C.layer false = C.layer true := fixed_shores fixed
    let H := C.H.induce (C.layer false)
    let w : C.layer false := ⟨v.val,eq.symm ▸ v.property⟩
    let f : H →g R.graph.support := {
      toFun := fun z => ⟨z.val.val,inR false z.property⟩
      map_rel' := by
        intro a b h
        exact C.link R keep (u := a.val) (v := b.val) rfl rfl a.property (eq ▸ b.property) h }
    have inj : Function.Injective f := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : R.vertices => z.val) h))
    have step := walk_le f inj C.L u w
    rw [show f u = x from Subtype.ext ux, show f w = y from Subtype.ext vy] at step
    exact (C.typed.ordinary fixed u w).trans (Nat.cast_le.mpr step)
  · let H := crossingGraph C.H (C.layer false) (C.layer true)
    let f : H →g R.graph.support := {
      toFun := fun z => ⟨z.val.val,z.property.elim (inR false) (inR true)⟩
      map_rel' := by
        intro a b h
        obtain ⟨adj,⟨l,r⟩ | ⟨l,r⟩⟩ := h
        · exact C.link R keep (u := a.val) (v := b.val) rfl rfl l r adj
        · exact (C.link R keep (u := b.val) (v := a.val) rfl rfl r l adj.symm).symm }
    have inj : Function.Injective f := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : R.vertices => z.val) h))
    let l : (C.layer false ∪ C.layer true : Set C.U) := ⟨u.val,Or.inl u.property⟩
    let r : (C.layer false ∪ C.layer true : Set C.U) := ⟨v.val,Or.inr v.property⟩
    have step := walk_le f inj C.L l r
    rw [show f l = x from Subtype.ext ux, show f r = y from Subtype.ext vy] at step
    exact (C.typed.bipartite apart u v).trans (Nat.cast_le.mpr step)

end
end MultiTotal.Graph.Piece
