import MultiMain.StageExchange

/-!
## Exact imbalance of the two sides in Section 7

For an erased edge chosen at both endpoints, each endpoint contributes
one outgoing choice and no deficit. For an edge chosen at only one
endpoint the other endpoint contributes a deficit. Consequently the sum
of outgoing choices and deficits is exactly the number of incidences of
the union of the erased names. This identity counts parallel edges
separately. Names between the two sides cancel in the signed difference.
-/

namespace MultiTotal.Stage

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {R D : Finset E} {Q : V → Finset E} {m : V → ℕ} {d : ℕ}

def deficits (G : Graph V E) (Q : V → Finset E) (Y : Finset V) : ℕ :=
  ∑ x ∈ Y, (incoming G Q x \ Q x).card

/-- On names outside B, incidences in L and Z occur in opposite pairs.
Names not meeting either side are allowed. -/
def Opposite (G : Graph V E) (D B : Finset E) (L Z : Finset V) :=
  ∀ e ∈ D, e ∉ B → (G.a e ∈ L ↔ G.b e ∈ Z) ∧ (G.a e ∈ Z ↔ G.b e ∈ L)

namespace Erasure

variable (a : Erasure G R D m d Q)
include a

theorem erased_star (x : V) :
    (incoming G Q x \ Q x).card + m x = (G.star (univ.biUnion Q) x).card := by
  have eq : G.star (univ.biUnion Q) x = (incoming G Q x \ Q x) ∪ Q x := by
    ext e
    constructor
    · intro he
      obtain ⟨hit, inc⟩ := G.mem_star.mp he
      obtain ⟨y, _, hy⟩ := mem_biUnion.mp hit
      by_cases mine : e ∈ Q x
      · exact mem_union_right _ mine
      have ne : y ≠ x := fun h => mine (h ▸ hy)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨G.mem_star.mpr ⟨mem_univ _, inc⟩, y, ne, hy⟩, mine⟩)
    · intro he
      rcases mem_union.mp he with others | mine
      · obtain ⟨hit, y, _, hy⟩ := mem_filter.mp (mem_sdiff.mp others).1
        exact G.mem_star.mpr ⟨mem_biUnion.mpr ⟨y, mem_univ _, hy⟩, (G.mem_star.mp hit).2⟩
      · exact G.mem_star.mpr ⟨mem_biUnion.mpr ⟨x, mem_univ _, mine⟩,
          (G.mem_star.mp (a.eligible x mine)).2⟩
  rw [eq, card_union_of_disjoint sdiff_disjoint, a.size]

theorem erased_total (Y : Finset V) (B : Finset E) :
    deficits G Q Y + ∑ x ∈ Y, m x =
      (∑ x ∈ Y, (G.star (univ.biUnion Q \ B) x).card) +
      (∑ x ∈ Y, (G.star (univ.biUnion Q ∩ B) x).card) := by
  rw [deficits, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => (a.erased_star x).trans (Factor.retained G _ _ x).symm

theorem balance (L Z : Finset V) (B : Finset E) (cross : Opposite G D B L Z) :
    deficits G Q L + (∑ x ∈ L, m x) + (∑ x ∈ Z, (G.star (univ.biUnion Q ∩ B) x).card) =
    deficits G Q Z + (∑ x ∈ Z, m x) + (∑ x ∈ L, (G.star (univ.biUnion Q ∩ B) x).card) := by
  have same : (∑ x ∈ L, (G.star (univ.biUnion Q \ B) x).card) =
      ∑ x ∈ Z, (G.star (univ.biUnion Q \ B) x).card := by
    rw [G.sum_inc, G.sum_inc]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨hit, out⟩ := mem_sdiff.mp he
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp hit
    obtain ⟨left, right⟩ := cross e (mem_inter.mp (G.mem_star.mp (a.eligible x hx)).1).2 out
    simp only [left, right, add_comm]
  rw [a.erased_total L B, a.erased_total Z B, same]
  omega

end Erasure
end
end MultiTotal.Stage
