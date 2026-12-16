import MultiMain.Pads
import MultiMain.InitialTests
import TotalColoring.RestoreLayoutCopies

/-! The first restoration preserves the two sides of each pad and
keeps the original short-side stars simple in every copy. -/

namespace MultiTotal.Stage

open Finset TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V]
    {G : Graph V E} {D : Finset E} {d N : ℕ} [NeZero d]

theorem Opposite.initial_copies {B : Finset E} {L Z : Finset V}
    (h : Opposite G D B L Z) (C : Finset E) (q : V → ℕ)
    (i : Copies d) :
    Opposite ((G.spanning C).restored (d := d) q) (initial C D q d) (initial C B q d)
      (layer i L) (layer i Z) := by
  rintro (⟨j,w⟩ | b) he out
  · have old : w.val ∈ D := (mem_filter.mp he).2
    have away : w.val ∉ B := fun hb => out (mem_filter.mpr ⟨mem_univ _, hb⟩)
    obtain ⟨left, right⟩ := h w.val old away
    change ((j,G.a w.val) ∈ layer i L ↔ (j,G.b w.val) ∈ layer i Z) ∧
      ((j,G.a w.val) ∈ layer i Z ↔ (j,G.b w.val) ∈ layer i L)
    simp only [mem_layer, left, right, and_self]
  · exact False.elim (mem_filter.mp he).2

variable [DecidableEq V] {T : Finset (Finset V)} {B : I → Finset E}
    {L Z : I → Finset V} {a : I → ℝ}

theorem Pads.initial_copies (g : Pads G D T B L Z a d N)
    (C : Finset E) (q : V → ℕ) :
    Pads ((G.spanning C).restored (d := d) q) (initial C D q d) (layers (Copies d) T)
      (fun k : Copies d × I => initial C (B k.2) q d)
      (parts (Copies d) L) (parts (Copies d) Z) (fun k => a k.2) d N := by
  refine ⟨fun k => layer_mem_layers k.1 (g.left k.2),
    fun k => layer_mem_layers k.1 (g.right k.2),
    parts_disjoint _ g.sepL, parts_disjoint _ g.sepZ,
    fun k l => layer_disjoint k.1 l.1 (g.sep k.2 l.2), ?_, ?_, ?_, ?_, ?_,
    fun k => (g.opposite k.2).initial_copies C q k.1⟩
  · intro k
    simpa only [parts, card_layer] using g.order k.2
  · intro k
    simpa only [parts, card_layer] using g.offset k.2
  · intro k
    simpa only [parts, card_layer] using g.size k.2
  · rintro ⟨i, k⟩ ⟨j, z⟩ hz e he
    obtain ⟨eq, hit⟩ : i = j ∧ z ∈ Z k := (mem_layer _ _ _).mp hz
    obtain ⟨w, _, old, other⟩ := initial_at he
    rw [other]
    exact (mem_layer _ _ _).mpr ⟨eq, g.cross k z hit w.val old⟩
  · rintro ⟨i, k⟩ ⟨j, z⟩ hz e he e' he' same
    have hit : z ∈ Z k := ((mem_layer _ _ _).mp hz).2
    obtain ⟨w, ew, old, other⟩ := initial_at he
    obtain ⟨w', ew', old', other'⟩ := initial_at he'
    rw [other, other'] at same
    have eq : w = w' := Subtype.ext (g.simple k z hit old old' (congrArg Prod.snd same))
    rw [ew, ew', eq]

end
end MultiTotal.Stage
