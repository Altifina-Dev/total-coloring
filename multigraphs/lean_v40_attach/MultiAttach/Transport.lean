import MultiAttach.Push
import MultiTotalNext.PadUnion

/-! A coloring on the union of the old and added names restricts
to the old graph without changing any old edge color. -/

namespace MultiTotal.Attach

open Finset
open scoped Classical
noncomputable section

variable {V W E F : Type} [Fintype E] [Fintype F] (G : Graph V E)

section Overlay

variable (H : Graph V F)

theorem overlay_pull {p : ℕ} {c : E ⊕ F → Fin p}
    (hc : ∀ x, Set.InjOn c ((G.overlay H).star univ x)) :
    ∀ x, Set.InjOn (fun e => c (.inl e)) (G.star univ x) := by
  intro x e he f hf eq
  have sub (a : E) (ha : a ∈ G.star univ x) :
      Sum.inl a ∈ (G.overlay H).star univ x :=
    (G.overlay H).mem_star.mpr ⟨mem_univ _,(G.mem_star.mp ha).2⟩
  exact Sum.inl.inj (hc x (sub e he) (sub f hf) eq)

theorem overlay_boundary (S : Finset V) :
    ((G.overlay H).boundary S).card = (G.boundary S).card + (H.boundary S).card := by
  unfold Graph.boundary
  rw [card_filter,card_filter,card_filter,Fintype.sum_sum_type]
  rfl

theorem overlay_boundary_star (S : Finset V) (x : V) :
    ((G.overlay H).star ((G.overlay H).boundary S) x).card =
      (G.star (G.boundary S) x).card + (H.star (H.boundary S) x).card := by
  unfold Graph.star Graph.boundary
  simp only [filter_filter,card_filter,Fintype.sum_sum_type]
  rfl

theorem overlay_inside_star (S : Finset V) (x : V) :
    ((G.overlay H).star ((G.overlay H).inside S) x).card =
      (G.star (G.inside S) x).card + (H.star (H.inside S) x).card := by
  unfold Graph.star Graph.inside
  simp only [filter_filter,card_filter,Fintype.sum_sum_type]
  rfl

end Overlay

theorem transport (π : V → W) (ok : ∀ e, π (G.a e) ≠ π (G.b e)) (H : Graph W F)
    {p : ℕ} {c : E ⊕ F → Fin p}
    (hc : ∀ y, Set.InjOn c (((push G π ok).overlay H).star univ y)) :
    ∀ x, Set.InjOn (fun e => c (.inl e)) (G.star univ x) :=
  pull G π ok (overlay_pull _ H hc)

end
end MultiTotal.Attach
