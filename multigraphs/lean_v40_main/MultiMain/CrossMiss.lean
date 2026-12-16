import MultiMain.Capacity
import TotalColoring.RestoreRestrict
import TotalColoring.RestoreMatch

/-!
## Misses when projecting matchings to one copy

The multiplicity constraint is needed only for edges between different
copies. A new miss at x can be assigned a distinct neighbor outside its
copy, even when some pairs within the copy occur in several colors.
-/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Restore TotalColoring.Round
open scoped Classical
noncomputable section

variable {V E C : Type} {r d : ℕ}

theorem restrict_requests_le [Fintype C] [Fintype V] [DecidableEq C]
    (i : C) (M : Fin r → SimpleGraph (C × V))
    (H : SimpleGraph (C × V)) [DecidableRel H.Adj]
    (sub : ∀ j y z, (M j).Adj y z → y.1 ≠ z.1 → H.Adj y z)
    (once : ∀ x y : C × V, x.1 ≠ y.1 → times M x y ≤ 1) (x : V) :
    requests (restrict i ∘ M) x ≤ requests M (i,x) +
      ((H.neighborFinset (i,x)).filter fun z => i ≠ z.1).card := by
  let old := univ.filter fun j => free (M j) (i,x)
  let now := univ.filter fun j => free ((restrict i ∘ M) j) x
  let out := (H.neighborFinset (i,x)).filter fun z => i ≠ z.1
  have witness (j : ↥(now \ old)) : ∃ z ∈ out, (M j.val).Adj (i,x) z := by
    obtain ⟨miss, used⟩ := mem_sdiff.mp j.property
    have no : ¬ free (M j.val) (i,x) := fun h => used (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨⟨k,y⟩, h⟩ := not_forall.mp no
    have adj := not_not.mp h
    have ne : i ≠ k := by
      rintro rfl
      exact (mem_filter.mp miss).2 y adj
    exact ⟨(k,y), mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr
      (sub j.val _ _ adj ne), ne⟩, adj⟩
  choose pick hit adj using witness
  have bound : (now \ old).card ≤ out.card := by
    rw [← card_attach]
    refine card_le_card_of_injOn pick (fun j _ => hit j) ?_
    intro j _ k _ eq
    have uniq := card_le_one.mp (once (i,x) (pick j) (mem_filter.mp (hit j)).2)
    apply Subtype.ext
    exact uniq j.val (mem_filter.mpr ⟨mem_univ _, adj j⟩) k.val
      (mem_filter.mpr ⟨mem_univ _, eq.symm ▸ adj k⟩)
  change now.card ≤ old.card + out.card
  have split := card_sdiff_add_card_inter now old
  have inside : (now ∩ old).card ≤ old.card := card_le_card inter_subset_right
  omega

variable [Fintype V] [Fintype E] [NeZero d] (G : Graph V E)

theorem join_bound (q : V → ℕ) (low : ∀ x, q x ≤ d) (i : Copies d) (x : V) :
    cross ((G.restored (d := d) q).view univ) i x ≤ q x := by
  let J := joins (d := d) q
  let H := (G.restored (d := d) q).view univ
  have sub : ((H.neighborFinset (i,x)).filter fun z => i ≠ z.1) ⊆ J.neighborFinset (i,x) := by
    intro z hz
    obtain ⟨hit, ne⟩ := mem_filter.mp hz
    obtain ⟨e, _, he⟩ := (H.mem_neighborFinset _ _).mp hit
    rcases e with ⟨j,e⟩ | b
    · change ((j,G.a e) = (i,x) ∧ (j,G.b e) = z) ∨
        ((j,G.a e) = z ∧ (j,G.b e) = (i,x)) at he
      rcases he with ⟨a,b⟩ | ⟨b,a⟩
      all_goals
        have first : j = i := congrArg Prod.fst a
        have second : j = z.1 := congrArg Prod.fst b
        exact (ne (first.symm.trans second)).elim
    · change (simpleNames J).Joins b (i,x) z at he
      apply (J.mem_neighborFinset _ _).mpr
      rcases he with ⟨a,b'⟩ | ⟨b',a⟩
      · rw [← a, ← b']
        exact simpleNames_adj J b
      · rw [← a, ← b']
        exact (simpleNames_adj J b).symm
  refine (card_le_card sub).trans_eq ?_
  rw [SimpleGraph.card_neighborFinset_eq_degree, ← simpleNames_deg]
  exact joins_deg q low i x

end
end MultiTotal.Stage
