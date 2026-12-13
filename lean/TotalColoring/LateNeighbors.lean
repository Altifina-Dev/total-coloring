import TotalColoring.LateSigns

/-! A level of palette division for a batch of vertices whose closed
neighborhoods are disjoint. The active neighbors at a slot are the
neighbors whose colors still share its current palette. -/

namespace TotalColoring.LateChoice

open Finset
open scoped Classical
noncomputable section

variable {X B : Type} [Fintype X] [DecidableEq X] [DecidableEq B]

theorem split_neighbors (N : X → Finset X) (loopless : ∀ x, x ∉ N x)
    (Y : Finset X) (sep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
      Disjoint (insert x (N x)) (insert y (N y)))
    (v : X → B) (two : ∀ b, (univ.filter fun x => v x = b).card ≤ 2)
    (label : X → Bool ≃ Bool) :
    ∃ f : B → Bool, ∀ x ∈ Y, 2 ≤ (N x).card →
      ∃ y ∈ N x, label x (f (v x)) ≠ label y (f (v y)) := by
  let T := Y.filter fun x => 2 ≤ (N x).card
  have pick (i : T) : ∃ t ⊆ N i.val, t.card = 2 :=
    exists_subset_card_eq (mem_filter.mp i.property).2
  choose t sub size using pick
  let triple (i : T) := insert i.val (t i)
  have incl (i : T) : triple i ⊆ insert i.val (N i.val) := insert_subset_insert _ (sub i)
  have h : Triples triple v := by
    refine ⟨?_, ?_, two⟩
    · intro i
      unfold triple
      rw [card_insert_of_notMem (fun a => loopless i.val (sub i a)), size]
    · intro i j ne
      exact (sep i.val (mem_filter.mp i.property).1 j.val (mem_filter.mp j.property).1
        (fun e => ne (Subtype.ext e))).mono (incl i) (incl j)
  obtain ⟨f, good⟩ := h.split_all label
  refine ⟨f, ?_⟩
  intro x hx big
  let i : T := ⟨x, mem_filter.mpr ⟨hx, big⟩⟩
  obtain ⟨a, ha, b, hb, ne⟩ := good i
  by_contra! no
  have eq (z) (hz : z ∈ triple i) : label x (f (v x)) = label z (f (v z)) := by
    rcases mem_insert.mp (incl i hz) with rfl | h
    · rfl
    · exact no z h
  exact ne ((eq a ha).symm.trans (eq b hb))

end
end TotalColoring.LateChoice
