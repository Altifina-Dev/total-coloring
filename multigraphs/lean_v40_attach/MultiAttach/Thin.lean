import MultiAttach.Target
import MultiAttach.Push
import MultiAttach.Internal
import MultiOdd.Potential
import MultiTotalNext.PadUnion

/-!
Between two positions on the original side the assembled graph has
only the original names whose endpoints both stayed in place.
-/

namespace MultiTotal.Attach

open Finset Graph
open scoped Classical

private theorem bundle_left_iff {W E : Type} [Fintype E] {G : Graph W E} {x y : W} {e : E} :
    e ∈ G.bundle x y ↔ x ≠ y ∧ G.Inc x e ∧ G.Inc y e := by
  rw [bundle,mem_filter,and_iff_right (mem_univ _)]

variable {V E I : Type} {C F : I → Type}
    (G : Graph V E) (loc : V → Option (Σ i, C i)) (sep : Separate G loc)
    (H : ∀ i, Graph (C i) (F i)) [Fintype V] [Fintype E]

theorem mem_push_bundle_left (x y : V) {e : E} :
    e ∈ (push G (target loc) sep.ok).bundle (.inl x) (.inl y) ↔
      x ∈ stays loc ∧ y ∈ stays loc ∧ e ∈ G.bundle x y := by
  rw [bundle_left_iff,bundle_left_iff,mem_stays,mem_stays]
  simp only [ne_eq,Sum.inl.injEq,Inc,push,Function.comp_apply,target_left]
  grind

theorem thin_left [Fintype I] [∀ i, Fintype (F i)]
    (thin : Odd.Thin G (stays loc)) (x y : V) :
    (((push G (target loc) sep.ok).overlay (blocks V H)).bundle (.inl x) (.inl y)).card ≤ 2 := by
  have none : (blocks V H).bundle (.inl x) (.inl y) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨i,e⟩ h
    have inc := (bundle_left_iff.mp h).2.1
    simp [Inc,node] at inc
  rw [overlay_bundle,none,card_empty,add_zero]
  rcases ((push G (target loc) sep.ok).bundle (.inl x) (.inl y)).eq_empty_or_nonempty with
    empty | ⟨e,he⟩
  · rw [empty,card_empty]
    exact Nat.zero_le _
  obtain ⟨hx,hy,_⟩ := (mem_push_bundle_left G loc sep x y).mp he
  refine (card_le_card ?_).trans (thin x hx y hy)
  exact fun _ h => ((mem_push_bundle_left G loc sep x y).mp h).2.2

end MultiTotal.Attach
