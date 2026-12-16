import MultiMain.StageExchange
import TotalColoring.StagesJoinData

/-! A projected sequence of matchings may use a pair more than once.
The multiplicity at a pair is bounded by the actual set of available
names. At a join between copies this upper bound is one. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Restore TotalColoring.Stages
open scoped Classical
noncomputable section

variable {V E : Type} {d r s : ℕ}

def times (J : Fin r → SimpleGraph V) (x y : V) :=
  (univ.filter fun i => (J i).Adj x y).card

theorem times_joined (i : Copies d) (J : Fin r → SimpleGraph V)
    (M : Fin s → SimpleGraph (Copies d × V)) (x y : V) :
    times (joined i J M) x y = times J x y + times M (i,x) (i,y) := by
  simp only [times,card_filter]
  rw [← (@finSumFinEquiv r s).sum_comp,Fintype.sum_sum_type]
  simp only [joined_left,joined_right]
  rfl

variable [Fintype E] (G : Graph V E)

theorem times_names [DecidableEq E] {F : Fin r → Finset E}
    (disj : Pairwise fun i j => Disjoint (F i) (F j)) (x y : V) :
    times (fun c => G.view (F c)) x y ≤ (G.bundle x y ∩ univ.biUnion F).card := by
  let C' := univ.filter fun c => (G.view (F c)).Adj x y
  have hit (c) (hc : c ∈ C') : ∃ e ∈ F c, e ∈ G.bundle x y := by
    have adj := (mem_filter.mp hc).2
    obtain ⟨e, he, hj⟩ := adj
    refine ⟨e, he, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have ne := G.ne e
    unfold Joins at hj
    unfold Inc
    grind
  choose e he hb using hit
  have size : C'.attach.card = C'.card := card_attach
  change C'.card ≤ _
  rw [← size]
  refine card_le_card_of_injOn (fun c : C' => e c.1 c.2)
    (fun c _ => mem_inter.mpr ⟨hb c.1 c.2,mem_biUnion.mpr ⟨c.val,mem_univ _,he c.1 c.2⟩⟩) ?_
  rintro ⟨i,hi⟩ _ ⟨j,hj⟩ _ eq
  change e i hi = e j hj at eq
  apply Subtype.ext
  change i = j
  by_contra ne
  exact disjoint_left.mp (disj ne) (he i hi) (eq.symm ▸ he j hj)


theorem bundle_spanning [DecidableEq E] (C : Finset E) (x y : V) :
    ((G.spanning C).bundle x y).card ≤ (G.bundle x y ∩ C).card := by
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro e he
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,e.property⟩

theorem names_remaining [DecidableEq E] {F : Fin r → Finset E}
    (disj : Pairwise fun i j => Disjoint (F i) (F j))
    (C : Finset E) (sub : C ⊆ univ \ univ.biUnion F) (x y : V) :
    times (fun c => G.view (F c)) x y + ((G.spanning C).bundle x y).card ≤
      (G.bundle x y).card := by
  have dis : Disjoint (G.bundle x y ∩ univ.biUnion F) (G.bundle x y ∩ C) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp (sub (mem_inter.mp g).2)).2 (mem_inter.mp h).2
  apply (Nat.add_le_add (times_names G disj x y) (bundle_spanning G C x y)).trans
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

variable [Fintype V] [NeZero d]

theorem internal_capacity (q : V → ℕ) (i : Copies d) (x y : V) :
    ((G.restored (d := d) q).bundle (i,x) (i,y)).card ≤ (G.bundle x y).card := by
  have ne : ¬ (joins (d := d) q).Adj (i,x) (i,y) := fun h => h.2.1 rfl
  rw [restored,overlay_bundle,simpleNames_bundle]
  simp only [ne,ite_false,add_zero]
  exact G.repeated_bundle _ _

theorem external_capacity (q : V → ℕ) (x y : Copies d × V) (ne : x.1 ≠ y.1) :
    ((G.restored (d := d) q).bundle x y).card ≤ 1 := by
  rw [restored,overlay_bundle,repeated_separate _ ne,card_empty,zero_add]
  exact ((simpleNames _).bundle_le _ _).trans (simpleNames_mu _)

end
end MultiTotal.Stage
