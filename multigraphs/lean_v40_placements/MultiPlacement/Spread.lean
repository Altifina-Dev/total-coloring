import MultiPlacement.Balanced

/-! On every unselected part the range of the late counts is
at most two. The same holds for the difference between parts. -/

namespace MultiTotal.Placement

open Finset Graph Bits Attach TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype V] [Fintype E] {G : Graph V E} {p : ℕ} {t bound : ℝ}

structure Spread (P : Parts I V) (picked : I → Prop) (A : G.Painting (Fin p)) : Prop where
  plain : ∀ a, ¬picked a → ∀ u v, A.coverage (P.part a) u ≤ A.coverage (P.part a) v + 2
  paired : ∀ a, ¬picked a → ∀ (s : ℤ) u v,
    A.offset (P.part a) (P.part (P.opposite a)) s u ≤
      A.offset (P.part a) (P.part (P.opposite a)) s v + 2

variable (P : Parts I V) (picked : I → Prop) (i : J → I)

local notation "groups" => (fun l => P.part (i l) ∪ P.part (P.opposite (i l)))
local notation "paired" => (fun l => P.opposite (i l) ≠ i l)
local notation "diff" =>
  (fun l => (Finset.card (P.part (i l)):ℤ) - Finset.card (P.part (P.opposite (i l))))

theorem Placed.spread {B T : J → Type} [∀ l, Fintype (B l)] [∀ l, Fintype (T l)]
    {loc : V → Option (Σ l, B l)} {sep : Separate G loc} {K : ∀ l, Graph (B l) (T l)}
    {D : PairedParts (V ⊕ Σ l, B l)}
    (h : Placed G groups (P.part ∘ i) (P.part ∘ P.opposite ∘ i) paired diff p t bound loc K)
    (opp : ∀ a, picked a → picked (P.opposite a)) (picks : ∀ l, picked (i l))
    (A : (assemble G loc sep K).Painting (Fin p)) (bal : D.Balanced A)
    (old : ∀ a, ¬picked a → (P.part a).map Function.Embedding.inl ∈ D.parts ∧
      D.mate ((P.part a).map Function.Embedding.inl) =
        (P.part (P.opposite a)).map Function.Embedding.inl)
    : Spread P picked (expand A) := by
  have off : ∀ a, ¬picked a → ∀ x ∈ P.part a, loc x = none := by
    intro a ha x hx
    apply (mem_stays loc).mp
    rw [h.stays]
    simp only [Odd.untouched,mem_filter,mem_univ,true_and]
    intro l hl
    rcases mem_union.mp hl with first | second
    · exact ha ((P.unique first hx) ▸ picks l)
    · exact ha ((P.unique second hx) ▸ opp _ (picks l))
  constructor
  · intro a ha u v
    rw [expand_coverage A _ (off a ha),expand_coverage A _ (off a ha)]
    exact bal.1 _ (old a ha).1 u v
  · intro a ha s u v
    have other : ¬picked (P.opposite a) := fun hp => ha (P.inv a ▸ opp _ hp)
    rw [Side.old_offset A _ _ (off a ha) (off _ other) s]
    have range := bal.2 _ (old a ha).1 u v
    rw [(old a ha).2] at range
    unfold Painting.offset
    omega

end
end MultiTotal.Placement
