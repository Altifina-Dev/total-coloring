import MultiGrouped.Layout

/-! The load of the representatives is the original boundary load,
so the initial layout also bounds the number of representatives. -/

namespace MultiTotal

theorem Division.numberBound_mono (μ d : ℕ) {θ b c : ℝ} (tp : 0 < θ) (bc : b ≤ c) :
    Division.numberBound μ d b θ ≤ Division.numberBound μ d c θ := by
  have ratio := div_le_div_of_nonneg_right bc (Nat.cast_nonneg (α := ℝ) d)
  have root := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left bc (by norm_num : (0:ℝ) ≤ 2))
  have debt := div_le_div_of_nonneg_right bc (show 0 ≤ θ*d by positivity)
  unfold Division.numberBound
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add le_rfl ratio) root) debt) (by positivity)) ratio

namespace Graph.Setup

open Finset TotalColoring.Host
open scoped Classical

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}
    [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d}
    [DecidableRel G.underlying.Adj] {n N m : ℕ}
    {α : ℕ → ℝ} {β γ r a η : ℝ}
    {Y : G.Extraction d n N m α r a β γ} {L : Y.later.Tests}

theorem capacity (R : Setup B S p) (h : R.frame.Layout Y L η θ) (tp : 0 < θ) (i : J) :
    ((B.block U i).card:ℝ) ≤ Division.numberBound μ d (2*η*d^2) θ := by
  have total := h.total i
  rw [R.block] at total
  have bound : Grouping.weight (P := P) G (C.body i) ≤ 2*η*d^2 :=
    (S.total B i).symm.trans_le total
  rw [B.card_block]
  exact (B.label i).size.trans (Division.numberBound_mono μ d tp bound)

end Graph.Setup
end MultiTotal
