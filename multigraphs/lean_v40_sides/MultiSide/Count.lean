import MultiDivision.Expand
import MultiDivision.Spoke
import MultiDivision.Signed

/-! Edges in the original late graph keep their names on expansion.
Count their two endpoints separately to include edges within one side. -/

namespace MultiTotal.Side

open Finset Attach
open scoped Classical
noncomputable section

variable {V E I L : Type} [Fintype E] {G : Graph V E}
    {C F : I → Type} {loc : V → Option (Σ i, C i)} {sep : Separate G loc}
    {H : ∀ i, Graph (C i) (F i)} [DecidableEq L]
    (M : (assemble G loc sep H).Painting L)

local notation "R" => (univ.map (Function.Embedding.inl : E ↪ E ⊕ Σ i, F i))

theorem expanded (S : Finset V) (A : Finset (V ⊕ Σ i, C i))
    (eq : ∀ x, target loc x ∈ A ↔ x ∈ S) (l : L) :
    (expand M).coverage S l =
    Group.incidences (assemble G loc sep H) ((R).filter fun e => M.color e = l) A := by
  have names : (R).filter (fun e => M.color e = l) =
      (univ.filter fun e => (expand M).color e = l).map Function.Embedding.inl := by
    exact Finset.filter_map ..
  rw [← (expand M).color_incidences,names,Group.incidences,Group.incidences,
    G.sum_inc,(assemble G loc sep H).sum_inc,sum_map]
  apply sum_congr rfl
  intro e _
  have a : (assemble G loc sep H).a (Function.Embedding.inl e) = target loc (G.a e) := rfl
  have b : (assemble G loc sep H).b (Function.Embedding.inl e) = target loc (G.b e) := rfl
  simp only [a,b,eq]

theorem expand_offset (S T : Finset V) (A B : Finset (V ⊕ Σ i, C i)) {s : ℤ}
    (left : ∀ x, target loc x ∈ A ↔ x ∈ S) (right : ∀ x, target loc x ∈ B ↔ x ∈ T)
    (diff : (A.card:ℤ) - B.card = s) :
    (expand M).offset S T s = M.realOffset (R) A B := by
  funext l
  rw [Graph.Painting.offset,Graph.Painting.realOffset,diff,expanded M S A left,expanded M T B right]

theorem coverage_bound (S : Finset V) (A : Finset (V ⊕ Σ i, C i))
    (eq : ∀ x, target loc x ∈ A ↔ x ∈ S) (l : L) :
    (expand M).coverage S l ≤ A.card := by
  rw [expanded M S A eq]
  exact (M.incidences_le A l (fun _ h => (mem_filter.mp h).2)).trans (card_filter_le _ _)

end
end MultiTotal.Side
