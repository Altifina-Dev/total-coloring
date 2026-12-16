import MultiMain.StageTransition
import TotalColoring.RestoreEnvelope

/-! Carry forward all forbidden pairs in every copy. A retained edge
does not increase this count, even if the copies of a parallel pair
are treated differently by the selected matchings. -/

namespace MultiTotal.Stage

open Finset SimpleGraph TotalColoring.Restore TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] [DecidableEq E]
    {G : Graph V E} {C K : Finset E} {X : Graph V F} {q : V → ℕ}
    {d l : ℕ} [NeZero d] {θ γ : ℝ}

theorem fresh_neighbors (G : Graph V E) (C K : Finset E) (X : Graph V F)
    (q : V → ℕ) (d : ℕ) [NeZero d] (low : ∀ x, q x ≤ d) (i : Copies d) (x : V) :
    let H := (successor G C K X q d).view univ
    ((H.neighborFinset (i,x)).filter fun z =>
      ¬ (i = z.1 ∧ (G.view C).Adj x z.2)).card ≤ X.deg x + q x := by
  let J := successor G C K X q d
  let O := originals C K univ F q d
  have sub : ((J.view univ).neighborFinset (i,x) |>.filter fun z =>
      ¬ (i = z.1 ∧ (G.view C).Adj x z.2)) ⊆ (J.view (univ \ O)).neighborFinset (i,x) := by
    intro z hz
    obtain ⟨hit,other⟩ := mem_filter.mp hz
    rw [mem_neighborFinset] at hit ⊢
    obtain ⟨e,he,h⟩ := hit
    refine ⟨e,mem_sdiff.mpr ⟨he,?_⟩,h⟩
    intro old
    apply other
    rcases e with ⟨j,w | f⟩ | b
    · have kept : w.val ∈ C := (mem_sdiff.mp w.property).1
      change ((j,G.a w.val) = (i,x) ∧ (j,G.b w.val) = z) ∨
        ((j,G.a w.val) = z ∧ (j,G.b w.val) = (i,x)) at h
      obtain ⟨k,y⟩ := z
      simp only [Prod.mk.injEq] at h
      refine ⟨?_,w.val,kept,?_⟩
      · change i = k
        grind
      · change G.Joins w.val x y
        unfold Graph.Joins
        grind
    · exact False.elim (mem_filter.mp old).2
    · exact False.elim (mem_filter.mp old).2
  have eq := originals_extra (G := G) (D := univ) (C := C) (K := K) (X := X) low i x
  rw [show (C \ K) \ univ = ∅ by ext; simp] at eq
  have zero : G.star ∅ x = ∅ := by simp [Graph.star]
  rw [zero,card_empty,zero_add] at eq
  apply (card_le_card sub).trans
  rw [card_neighborFinset_eq_degree]
  exact (Factor.view_degree J (univ \ O) (i,x)).trans eq.le

theorem next_forbidden [DecidableEq V] (F₀ : SimpleGraph V) [DecidableRel F₀.Adj]
    (sub : G.view C ≤ F₀) (low : ∀ x, q x ≤ d)
    (before : ∀ x, (F₀.degree x : ℝ) ≤ d + changes d l θ γ)
    (bound : ∀ x, (X.deg x:ℝ) + q x ≤ 3 * err d) (z : Copies d × V) :
    ((clone (Copies d) F₀ ⊔ (successor G C K X q d).view univ).degree z : ℝ) ≤
      d + changes d (l+1) θ γ := by
  obtain ⟨i,x⟩ := z
  have cnt := envelope_degree (G.view C) F₀ ((successor G C K X q d).view univ)
    (fun y => X.deg y + q y) sub (fresh_neighbors G C K X q d low) i x
  apply (Nat.cast_le.mpr cnt).trans
  unfold changes at before ⊢
  push_cast
  linarith only [before x,bound x,show 0 ≤ err d by unfold err; positivity]

end
end MultiTotal.Stage
