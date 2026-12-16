import MultiSide.Lift
import MultiSide.Local

/-!
# A paired block in the assembled graph

Use the same local assignment for the spokes, the center degree and
the sum of missing colors over the two sets of representatives.
-/

namespace MultiTotal.Side

open Finset Graph Attach
open scoped Classical

variable {V E I : Type} {C F : I → Type}
    [Fintype V] [Fintype E] [Fintype I] [∀ i, Fintype (C i)] [∀ i, Fintype (F i)]
    (G : Graph V E) (loc : V → Option (Σ i, C i)) (sep : Separate G loc)
    (H : ∀ i, Graph (C i) (F i)) (i : I)
    {p cut : ℕ} {θ : ℝ} {s : ℤ} {A B : Finset (C i)} {z : C i}
    (h : Paired (H i) p cut (load G loc i) θ s A B z)

local notation "K" => assemble G loc sep H
local notation "u" => node V C i

include h

theorem lift_spoke :
    SpokeData (K) (realEdges E (Σ j, F j)) (A.map (u)) (B.map (u)) ((u) z) :=
  lift_data G loc sep H i h.data h.zero

theorem lift_budget :
    ∃ b τ, Group.Slack p b θ ((K).deg ((u) z)) τ ∧
      ∑ x ∈ A.map (u) ∪ B.map (u), (p - (K).deg x) = τ := by
  obtain ⟨b,τ,slack,total⟩ := h.budget
  refine ⟨b,τ,?_,(lift_missing G loc sep H i A B p).trans total⟩
  rw [degree_node,h.zero,zero_add]
  exact slack

theorem lift_cap (x) (hx : x ∈ A.map (u) ∪ B.map (u)) :
    (((K).star (realEdges E (Σ j, F j)) x).card : ℝ) ≤ p/50 := by
  rw [← map_union] at hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
  rw [real_degree]
  exact h.cap v hv

end MultiTotal.Side
