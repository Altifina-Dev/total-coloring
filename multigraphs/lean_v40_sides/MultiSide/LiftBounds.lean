import MultiSide.LiftPaired

/-!
# Signed bounds on a paired block in the common coloring

Balance is needed on the union of the representatives alone.
The center, which lies outside this union, supplies the signed
spoke contribution.
-/

namespace MultiTotal.Side

open Finset Graph Attach
open scoped Classical

private theorem on_union {V E L : Type} [inst : DecidableEq V] [Fintype E]
    [Fintype L] [DecidableEq L] {G : Graph V E} {M : G.Painting L}
    {T : PairedParts V} {A B : Finset V} {z : V} {R : Finset E}
    {p b τ : ℕ} {θ : ℝ} (card : Fintype.card L = p) (bal : T.Balanced M)
    (data : SpokeData G R A B z) (parts : A ∪ B ∈ T.parts)
    (miss : (∑ x ∈ A ∪ B, (p - G.deg x)) = τ)
    (slack : Group.Slack p b θ (G.deg z) τ) :
    Bits.ReplacementBounds (M.realOffset R A B) p (G.deg z) τ θ := by
  have eq := Subsingleton.elim inst (Classical.typeDecidableEq V)
  subst inst p
  exact bal.replaced_spoke data parts miss slack

variable {V E I L : Type} {C F : I → Type}
    [Fintype V] [Fintype E] [Fintype I] [∀ i, Fintype (C i)] [∀ i, Fintype (F i)]
    [Fintype L] [DecidableEq L]
    (G : Graph V E) (loc : V → Option (Σ i, C i)) (sep : Separate G loc)
    (H : ∀ i, Graph (C i) (F i)) (i : I)
    {p cut : ℕ} {θ : ℝ} {s : ℤ} {A B : Finset (C i)} {z : C i}

local notation "K" => assemble G loc sep H
local notation "u" => node V C i

theorem lift_bounds (h : Paired (H i) p cut (load G loc i) θ s A B z)
    (M : (K).Painting L) (card : Fintype.card L = p)
    {T : PairedParts (V ⊕ Σ i, C i)} (bal : T.Balanced M)
    (parts : A.map (u) ∪ B.map (u) ∈ T.parts) :
    ∃ τ, Bits.ReplacementBounds (M.realOffset (realEdges E (Σ j, F j)) (A.map (u)) (B.map (u)))
      p ((K).deg ((u) z)) τ θ := by
  obtain ⟨b,τ,slack,miss⟩ := lift_budget G loc sep H i h
  exact ⟨τ,on_union card bal (lift_spoke G loc sep H i h) parts miss slack⟩

end MultiTotal.Side
