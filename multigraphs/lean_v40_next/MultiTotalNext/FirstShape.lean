import MultiTotalNext.FirstWalks
import MultiTotalNext.FirstLinks

/-! The retained multigraph on the union of a pair of enlarged shores.
Coincident shores give an ordinary core, disjoint shores give a bipartite core.
The edge names and palettes are inherited from the host. -/

namespace MultiTotal.Graph

open Finset Overfull
open scoped Classical
noncomputable section

variable {V E : Type} {q : ℕ}

def shore (U S : Finset V) : Finset ↥U := univ.filter fun x => x.val ∈ S

theorem mem_shore {U S : Finset V} {x : ↥U} : x ∈ shore U S ↔ x.val ∈ S := by
  simp [shore]

theorem card_shore {U S : Finset V} (sub : S ⊆ U) : (shore U S).card = S.card := by
  apply card_bij (fun x _ => x.val)
  · exact fun _ hx => mem_shore.mp hx
  · exact fun _ _ _ _ he => Subtype.ext he
  · exact fun v hv => ⟨⟨v, sub hv⟩, mem_shore.mpr hv, rfl⟩

def shoreShape (S T : Finset V) : CoreShape ↥(S ∪ T) :=
  if S = T then .ordinary else .bipartite (shore (S ∪ T) S) (shore (S ∪ T) T)

theorem shore_size (S T : Finset V) :
    (shoreShape S T).size = max S.card T.card := by
  unfold shoreShape
  split
  · next eq =>
      subst T
      simp [CoreShape.size]
  · rw [CoreShape.size, card_shore subset_union_left, card_shore subset_union_right]

theorem admissible_shores (S T : Finset V) (x y : ↥(S ∪ T)) :
    (shoreShape S T).admissible x y ↔ x.val ∈ S ∧ y.val ∈ T := by
  unfold shoreShape
  split
  · next eq =>
      subst T
      have hx := x.property
      have hy := y.property
      simp_all [CoreShape.admissible]
  · simp [CoreShape.admissible, mem_shore]

theorem nonempty_shores {S T : Finset V} (left : S.Nonempty) (right : T.Nonempty) :
    Palette.properShores (shoreShape S T) := by
  unfold shoreShape
  split
  · trivial
  · rw [Palette.properShores, ← card_pos, ← card_pos, card_shore subset_union_left,
      card_shore subset_union_right]
    exact ⟨card_pos.mpr left, card_pos.mpr right⟩

variable [Fintype E] (G : Graph V E)

private theorem mem_shore_bundle {H : Graph V E} {x y : V} {e : E} :
    e ∈ H.bundle x y ↔ x ≠ y ∧ H.Inc x e ∧ H.Inc y e := by
  rw [bundle, mem_filter, and_iff_right (mem_univ _)]

def retain_shores (S T : Finset V) (P : V → Finset (Fin q)) : RetainedCore G q where
  vertices := S ∪ T
  edges := G.across S T
  left _ he := by
    rcases (mem_filter.mp he).2 with h | h
    · exact mem_union_left _ h.1
    · exact mem_union_right _ h.1
  right _ he := by
    rcases (mem_filter.mp he).2 with h | h
    · exact mem_union_right _ h.2
    · exact mem_union_left _ h.2
  shape := shoreShape S T
  palette x := P x.val

private theorem fits_pair {S T : Finset V} (dis : Disjoint S T)
    (H : SimpleGraph ↥(S ∪ T))
    (edges : ∀ x y, H.Adj x y → (x.val ∈ S ∧ y.val ∈ T) ∨ (x.val ∈ T ∧ y.val ∈ S)) :
    (CoreShape.bipartite (shore (S ∪ T) S) (shore (S ∪ T) T)).fits H := by
  refine ⟨disjoint_left.mpr (fun x hx hy =>
    disjoint_left.mp dis (mem_shore.mp hx) (mem_shore.mp hy)), ?_, ?_⟩
  · ext x
    simp only [mem_union, mem_shore, mem_univ, iff_true]
    exact mem_union.mp x.property
  · simpa only [mem_shore] using edges

theorem shores_fit {S T : Finset V} (sep : S = T ∨ Disjoint S T) (P : V → Finset (Fin q)) :
    let C := G.retain_shores S T P
    C.shape.fits C.graph.support := by
  let C := G.retain_shores S T P
  change (shoreShape S T).fits C.graph.support
  unfold shoreShape
  split
  · trivial
  · next ne =>
      refine fits_pair (sep.resolve_left ne) C.graph.support ?_
      intro x y adj
      obtain ⟨e, he⟩ := adj
      obtain ⟨diff, ex, ey⟩ := mem_shore_bundle.mp he
      have dif : x.val ≠ y.val := fun h => diff (Subtype.ext h)
      have ex' := (C.inc_iff x e).mp ex
      have ey' := (C.inc_iff y e).mp ey
      have edge : e.val ∈ G.across S T := e.property
      have cross := (mem_filter.mp edge).2
      grind [Inc]

end
end MultiTotal.Graph
