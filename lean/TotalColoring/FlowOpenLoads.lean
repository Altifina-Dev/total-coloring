import TotalColoring.FlowOpenTests

/-! Bound each test by the number of active routes through its sites.
In the reverse direction each visit identifies a vertex test and
at most one part test. A terminal core has two possible orientations. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {V C I : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {S : Finset V} {n : ℕ} {T τ : ℝ} (D : System C S n T τ)
    (part core : I → Finset V)

def openSites : OpenIndex V C I → Finset V
  | .inl x => {x}
  | .inr (.inl (_,i)) => part i
  | .inr (.inr i) => core i

theorem open_load {B m : ℕ} (support : D.RowSupport B)
    (active : Finset (Trial V C n)) (pos : ∀ p ∈ active, 0 < full S D.weights p)
    (one : 1 ≤ m) (small : ∀ i, (part i).card ≤ m) (size : ∀ i, (core i).card ≤ m)
    (i : OpenIndex V C I) :
    (openPaths part core n i ∩ active).card ≤ m * (Fintype.card C * routeCap n B) := by
  have cap : (openSites part core i).card ≤ m := by
    rcases i with v | (⟨c,i⟩ | i)
    · exact (card_singleton _).trans_le one
    · exact small i
    · exact size i
  refine le_trans (D.visits_card_of_set support (openSites part core i) _ ?_)
    (Nat.mul_le_mul_right _ cap)
  intro p hp
  obtain ⟨hit, act⟩ := mem_inter.mp hp
  refine ⟨pos p act, ?_⟩
  rcases i with v | (⟨c,i⟩ | i)
  · exact ⟨v, mem_singleton_self _, (mem_open_vertex part core n p v).mp hit⟩
  · obtain ⟨v, hv, inside⟩ := not_disjoint_iff.mp ((mem_open_part part core n p c i).mp hit).2
    exact ⟨v, inside, hv⟩
  · exact ⟨p.2.2.1, (mem_open_core part core n p i).mp hit, (D.ends_visit (pos p act)).2⟩

theorem open_reverse [Fintype I] [DecidableEq I]
    (few : ∀ x, (univ.filter fun i => x ∈ part i).card ≤ 1)
    (pairs : ∀ x, (univ.filter fun i => x ∈ core i).card ≤ 2)
    (p : Trial V C n) : (readers univ (openPaths part core n) p).card ≤ 2*(2*n+4)+2 := by
  let W := (visits p).biUnion fun x => univ.filter fun i => x ∈ part i
  have cnt : W.card ≤ (visits p).card := by
    refine le_trans card_biUnion_le ?_
    simpa using sum_le_sum (s := visits p) fun x _ => few x
  let Z := univ.filter fun i => p.2.2.1 ∈ core i
  let A := (visits p).image (Sum.inl : V → OpenIndex V C I)
  let B := W.image (fun i => (Sum.inr (.inl (p.1,i)) : OpenIndex V C I))
  let E := Z.image (fun i => (Sum.inr (.inr i) : OpenIndex V C I))
  have sub : readers univ (openPaths part core n) p ⊆ A ∪ B ∪ E := by
    intro i hi
    have read := (mem_filter.mp hi).2
    rcases i with v | (⟨c,i⟩ | i)
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨v, (mem_open_vertex part core n p v).mp read, rfl⟩))
    · obtain ⟨rfl, meet⟩ := (mem_open_part part core n p c i).mp read
      obtain ⟨v, hit, inside⟩ := not_disjoint_iff.mp meet
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨i, mem_biUnion.mpr ⟨v, hit, mem_filter.mpr ⟨mem_univ _,inside⟩⟩, rfl⟩))
    · exact mem_union_right _ (mem_image.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_open_core part core n p i).mp read⟩, rfl⟩)
  rw [two_mul (2*n+4)]
  refine ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add ?_ ?_)
  · exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (visits_card p))
      (card_image_le.trans (cnt.trans (visits_card p))))
  · exact card_image_le.trans (pairs p.2.2.1)

end
end TotalColoring.Oriented.System
