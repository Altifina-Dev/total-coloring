import MultiTotalNext.ProtectReplace

/-! Working and reserved edges after replacing protected-edge losses.
Every moved name has exactly one high endpoint. The working degree at
that endpoint is restored immediately. -/

namespace MultiTotal.Protect

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} (G : Graph V E) (W R F : Finset E)

def lost (x : V) := (G.star (W ∩ F) x).card

def available (high low : Finset V) (x : high) :=
  (G.star (R \ F) x.val).filter fun e => G.other x.val e ∈ low

def incoming (high : Finset V) (moves : high → Finset E) :=
  univ.biUnion moves

theorem star_delete (x : V) :
    (G.star (W \ F) x).card + lost G W F x = (G.star W x).card := by
  have a : G.star (W \ F) x = G.star W x \ G.star F x := by ext; simp; tauto
  have b : G.star (W ∩ F) x = G.star W x ∩ G.star F x := by ext; simp; tauto
  rw [lost,a,b,add_comm,card_inter_add_card_sdiff]

theorem star_insert {U A : Finset E} (dis : Disjoint U A) (v : V) :
    (G.star (U ∪ A) v).card = (G.star U v).card + (G.star A v).card := by
  have split : G.star (U ∪ A) v = G.star U v ∪ G.star A v := by ext; simp; tauto
  exact (congrArg card split).trans (card_union_of_disjoint
    (dis.mono (filter_subset _ _) (filter_subset _ _)))

variable {G W R F} {H L : Finset V} {A : ↥H → Finset E}

structure Replacements (G : Graph V E) (W R F : Finset E) (H L : Finset V)
    (A : ↥H → Finset E) : Prop where
  disjoint : Disjoint W R
  status : Disjoint H L
  choice : ∀ x, A x ⊆ available G R F H L x ∧ (A x).card = lost G W F x.val

namespace Replacements

variable (h : Replacements G W R F H L A)

include h

theorem names : incoming H A ⊆ R \ F := by
  intro e he
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp he
  exact (G.mem_star.mp (mem_filter.mp ((h.choice x).1 hx)).1).1

theorem endpoint {x : H} {e : E} (he : e ∈ A x) {y : V} (hy : G.Inc y e) :
    y = x.val ∨ y ∈ L := by
  have choice := mem_filter.mp ((h.choice x).1 he)
  have inc := (G.mem_star.mp choice.1).2
  have low := choice.2
  by_cases eq : y = x.val
  · exact Or.inl eq
  · right
    have same : y = G.other x.val e := by
      unfold Graph.other
      split <;> grind [Graph.Inc]
    exact same.symm ▸ low

theorem high (x : H) : G.star (incoming H A) x.val = A x := by
  ext e
  constructor
  · intro he
    obtain ⟨hit,inc⟩ := G.mem_star.mp he
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hit
    have eq : x = y := Subtype.ext ((h.endpoint hy inc).resolve_right
      (disjoint_left.mp h.status x.property))
    exact eq.symm ▸ hy
  · intro he
    exact G.mem_star.mpr ⟨mem_biUnion.mpr ⟨x,mem_univ _,he⟩,
      (G.mem_star.mp (mem_filter.mp ((h.choice x).1 he)).1).2⟩

theorem split :
    Disjoint ((W \ F) ∪ incoming H A) ((R \ incoming H A) ∪ F) := by
  have sub := h.names
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨h.disjoint.mono sdiff_subset sdiff_subset,sdiff_disjoint⟩,
    disjoint_union_right.mpr ⟨sdiff_disjoint.symm,?_⟩⟩
  exact disjoint_left.mpr fun _ he => (mem_sdiff.mp (sub he)).2

theorem equation (v : V) :
    (G.star ((W \ F) ∪ incoming H A) v).card + lost G W F v =
      (G.star W v).card + (G.star (incoming H A) v).card := by
  have dis : Disjoint (W \ F) (incoming H A) :=
    h.disjoint.mono sdiff_subset (h.names.trans sdiff_subset)
  rw [star_insert G dis]
  have := star_delete G W F v
  omega

theorem exact_high (x : H) :
    (G.star ((W \ F) ∪ incoming H A) x.val).card = (G.star W x.val).card := by
  have e := h.equation x.val
  rw [h.high,(h.choice x).2] at e
  exact Nat.add_right_cancel e

theorem outside {x : V} (hx : x ∉ L) :
    (G.star ((W \ F) ∪ incoming H A) x).card ≤ (G.star W x).card := by
  by_cases high : x ∈ H
  · exact (h.exact_high ⟨x,high⟩).le
  have no : G.star (incoming H A) x = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨hit,inc⟩ := G.mem_star.mp he
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hit
    exact high (((h.endpoint hy inc).resolve_right hx).symm ▸ y.property)
  have := h.equation x
  rw [no,card_empty] at this
  omega

end Replacements

end
end MultiTotal.Protect
