import TotalColoring.RestoreClone
import TotalColoring.RestoreRequests

/-! Restrict matchings to one copy. Each additional miss uses a
distinct edge leaving the copy. Edges staying in the copy may have
changed during subsequent rounds. -/

namespace TotalColoring.Restore

open Finset Round
open scoped Classical

variable {C V : Type} {r : ℕ} (i : C)

def restrict (G : SimpleGraph (C × V)) := G.comap (Prod.mk i)

theorem restrict_adj (G : SimpleGraph (C × V)) (x y : V) :
    (restrict i G).Adj x y ↔ G.Adj (i, x) (i, y) := Iff.rfl

theorem restrict_thin (G : SimpleGraph (C × V)) (h : Thin G) : Thin (restrict i G) := by
  intro x y z hy hz
  exact congrArg Prod.snd (h (i, x) (i, y) (i, z) hy hz)

variable (J : Fin r → SimpleGraph (C × V))

theorem restrict_disjoint (sep : Pairwise fun j k => Disjoint (J j) (J k)) :
    Pairwise fun j k => Disjoint ((restrict i ∘ J) j) ((restrict i ∘ J) k) := by
  intro j k ne
  exact SimpleGraph.disjoint_left.mpr fun x y h =>
    SimpleGraph.disjoint_left.mp (sep ne) (i, x) (i, y) h

theorem requests_le_restrict (x : V) : requests J (i, x) ≤ requests (restrict i ∘ J) x := by
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, fun y => (mem_filter.mp hj).2 (i, y)⟩

theorem restrict_requests_le [Fintype C] [Fintype V] [DecidableEq C]
    (H : SimpleGraph (C × V)) [DecidableRel H.Adj]
    (sub : ∀ j y z, (J j).Adj y z → y.1 ≠ z.1 → H.Adj y z)
    (sep : Pairwise fun j k => Disjoint (J j) (J k)) (x : V) :
    requests (restrict i ∘ J) x ≤ requests J (i, x) +
      ((H.neighborFinset (i, x)).filter fun z => i ≠ z.1).card := by
  let old := univ.filter fun j => free (J j) (i, x)
  let now := univ.filter fun j => free ((restrict i ∘ J) j) x
  let cross := (H.neighborFinset (i, x)).filter fun z => i ≠ z.1
  have witness (j : ↥(now \ old)) : ∃ z ∈ cross, (J j.val).Adj (i, x) z := by
    obtain ⟨miss, used⟩ := mem_sdiff.mp j.property
    have no : ¬ free (J j.val) (i, x) :=
      fun h => used (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨⟨k, y⟩, h⟩ := not_forall.mp no
    have adj := not_not.mp h
    have ne : i ≠ k := by
      rintro rfl
      exact (mem_filter.mp miss).2 y adj
    exact ⟨(k, y), mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr
      (sub j.val _ _ adj ne), ne⟩, adj⟩
  let pick := fun j => (witness j).choose
  have spec (j) : pick j ∈ cross ∧ (J j.val).Adj (i, x) (pick j) := (witness j).choose_spec
  have bound : (now \ old).card ≤ cross.card := by
    rw [← card_attach]
    refine card_le_card_of_injOn pick (fun j _ => (spec j).1) ?_
    intro j _ k _ eq
    by_contra ne
    have diff : j.val ≠ k.val := fun h => ne (Subtype.ext h)
    exact SimpleGraph.disjoint_left.mp (sep diff) _ _ (spec j).2 (eq.symm ▸ (spec k).2)
  change now.card ≤ old.card + cross.card
  have split := card_sdiff_add_card_inter now old
  have le : (now ∩ old).card ≤ old.card := card_le_card inter_subset_right
  omega

end TotalColoring.Restore
