import MultiGrouped.Extract
import MultiPlacement.ParityUpperCount

/-! Ungrouped ordinary parts have more than half the palette
size, since the decision to group precedes absorption. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a w : ℝ} (X : G.Extraction d n N m α r a β γ)
    (L : X.later.Tests) {c : Cutoffs N n}

local notation "hostP" => X.later.hostParts L X.bound X.positive X.first

theorem parity_order (first : X.FixedFirst c w)
    (parts : X.later.FixedPartBounds c L a w) (large : 50 ≤ d)
    (i : ↥X.A ⊕ X.later.idx) (hi : i ∈ (X.grouping L).K) (fixed : (hostP).opposite i = i) :
    d + 2 < 2 * ((hostP).part i).card := by
  have wide : 52 / 100 * (d:ℝ) < ((hostP).part i).card := by
    cases i with
    | inl s => exact (first.2 s.val s.property).2.1
    | inr j =>
      have eq : X.later.pair j = j := Sum.inr.inj fixed
      have bound := (parts j).2.2.2.1 ((X.group_later L j).mp hi)
      rw [eq,max_self] at bound
      exact bound
  have big : (50:ℝ) ≤ d := by exact_mod_cast large
  have lt : (d:ℝ) + 2 < 2 * ((hostP).part i).card := by linarith only [wide,big]
  exact_mod_cast lt

theorem parity_ungrouped {p r₀ : ℕ} {F : Type} {H : Graph V F}
    (first : X.FixedFirst c w) (parts : X.later.FixedPartBounds c L a w) (large : 50 ≤ d)
    (pal : r₀ + p = d + 2) (M : H.Painting (Fin r₀ ⊕ Fin p))
    (i : ↥X.A ⊕ X.later.idx) (hi : i ∈ (X.grouping L).K) (fixed : (hostP).opposite i = i) :
    (Ordinary.columns ((hostP).part i).card (M.coverage ((hostP).part i))).card <
      2 * ((hostP).part i).card := by
  apply lt_of_le_of_lt (card_le_univ _)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
  exact X.parity_order L first parts large i hi fixed

end
end MultiTotal.Graph.Extraction
