import TotalColoring.RoundMerge

/-! Deleting all edges at designated sites preserves a matching.
A new loss lies in the closed neighborhood of those sites, and a
component containing a deleted site consists of that site alone. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical

variable {X : Type}

theorem drop_thin (A : SimpleGraph X) (U : Finset X) (h : Thin A) :
    Thin (dropSites A U) :=
  fun x y z hy hz => h x y z hy.1 hz.1

variable [Fintype X]

theorem drop_losses [DecidableEq X] (A B : SimpleGraph X) (U T : Finset X) :
    0 ≤ losses (dropSites A U) T - losses A T ∧
    losses (dropSites A U) T - losses A T ≤ (T ∩ near (chain A B) U).card := by
  let before := T.filter fun x => free A x
  let after := T.filter fun x => free (dropSites A U) x
  have sub : before ⊆ after := by
    intro x hx
    obtain ⟨ht, old⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ht, fun y a => old y a.1⟩
  have cover : after ⊆ before ∪ (T ∩ near (chain A B) U) := by
    intro x hx
    obtain ⟨ht, now⟩ := mem_filter.mp hx
    by_cases h : x ∈ near (chain A B) U
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨ht, h⟩))
    refine mem_union.mpr (.inl (mem_filter.mpr ⟨ht, ?_⟩))
    intro y adj
    exact now y ⟨adj, fun hit => h (mem_near.mpr (.inl hit)),
      fun hit => h (mem_near.mpr (.inr ⟨y, hit, Or.inl adj⟩))⟩
  have bound := (card_le_card cover).trans (card_union_le _ _)
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card sub)), sub_le_iff_le_add'.mpr ?_⟩
  unfold losses
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr bound

theorem drop_size (A B : SimpleGraph X) (U : Finset X) {n : ℕ} (pos : 1 ≤ n)
    (bound : ∀ S : Finset X, ((chain A B).induce (S : Set X)).Connected →
      Disjoint S U → S.card ≤ n)
    (c : (chain (dropSites A U) (dropSites B U)).ConnectedComponent) :
    (univ.filter fun x => mark (dropSites A U) (dropSites B U) x = c).card ≤ n := by
  let H := chain (dropSites A U) (dropSites B U)
  let S := univ.filter fun x => mark (dropSites A U) (dropSites B U) x = c
  have same : (S : Set X) = c.supp := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  by_cases away : Disjoint S U
  · refine bound S ?_ away
    rw [same]
    have conn : (H.induce c.supp).Connected := c.connected_toSimpleGraph
    apply conn.mono
    intro x y adj
    exact (show H.Adj x.val y.val from adj).imp (fun e => e.1) (fun e => e.1)
  · obtain ⟨x, hx, hu⟩ := Finset.not_disjoint_iff.mp away
    have single : S ⊆ {x} := by
      intro y hy
      have reach : H.Reachable x y :=
        ConnectedComponent.exact ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      apply mem_singleton.mpr
      by_contra ne
      obtain ⟨z, adj⟩ := reach.nonempty_neighborSet_left (Ne.symm ne)
      rcases (show H.Adj x z from adj) with e | e <;> exact e.2.1 hu
    exact (card_le_card single).trans ((card_singleton x).le.trans pos)

end TotalColoring.Round
