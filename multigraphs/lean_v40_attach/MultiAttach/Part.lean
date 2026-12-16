import MultiAttach.Blocks
import MultiAttach.Target
import MultiOdd.Criterion

/-! The inverse image of a block consists of exactly the
vertices sent to that block. A set avoiding all blocks has
an inverse image no larger than itself. -/

namespace MultiTotal.Attach

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} {C F : I → Type}
    (G : Graph V E) (loc : V → Option (Σ i, C i)) (sep : Separate G loc)
    (H : ∀ i, Graph (C i) (F i))

variable [Fintype V] [∀ i, Fintype (C i)]

def part (i : I) := univ.filter (fun x => target loc x ∈ block V C i)

theorem part_iff {x : V} {i : I} :
    x ∈ part loc i ↔ ∃ z, loc x = some ⟨i,z⟩ := by
  simp only [part,block,mem_filter,mem_univ,true_and,mem_map]
  apply exists_congr
  intro z
  exact eq_comm.trans (target_right loc x ⟨i,z⟩)

theorem part_disjoint : Pairwise fun i j => Disjoint (part loc i) (part loc j) := by
  intro i j ne
  exact disjoint_left.mpr fun _ h h' => disjoint_left.mp (block_disjoint V C ne)
    (mem_filter.mp h).2 (mem_filter.mp h').2

def inverse (U : Finset (V ⊕ Σ i, C i)) := univ.filter fun x => target loc x ∈ U

variable [Fintype I]

theorem untouched_iff {v : V ⊕ Σ i, C i} :
    v ∈ Odd.untouched (block V C) ↔ ∃ x, v = .inl x := by
  rcases v with x | ⟨i,a⟩
  · simp [Odd.untouched]
  · have h : Sum.inr (⟨i,a⟩ : Σ j, C j) ∈ block V C i :=
      (node_mem_block V C i i a).mpr rfl
    simp only [Odd.untouched,mem_filter,mem_univ,true_and]
    exact ⟨fun no => False.elim (no i h),fun ⟨_,bad⟩ => nomatch bad⟩

theorem inverse_sub {U : Finset (V ⊕ Σ i, C i)} (out : U ⊆ Odd.untouched (block V C)) :
    inverse loc U ⊆ stays loc := by
  intro x hx
  obtain ⟨y,hy⟩ := untouched_iff.mp (out (mem_filter.mp hx).2)
  obtain ⟨a,rfl⟩ := (target_left loc _ _).mp hy
  exact (mem_stays loc).mpr a

theorem inverse_card {U : Finset (V ⊕ Σ i, C i)} (out : U ⊆ Odd.untouched (block V C)) :
    (inverse loc U).card ≤ U.card := by
  refine card_le_card_of_injOn (target loc) (fun _ hx => (mem_filter.mp hx).2) ?_
  intro x hx y hy eq
  have stay := (mem_stays loc).mp (inverse_sub loc out hy)
  exact ((target_left loc x y).mp
    (eq.trans ((target_left loc y y).mpr ⟨stay,rfl⟩))).2

end
end MultiTotal.Attach
