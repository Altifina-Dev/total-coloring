import MultiInputs.Pad
import MultiGrouped.ExtractBounds

/-! The normalized load determines each padding offset up to the
contribution of the remaining ports. Paired parts all come from
the later extraction and hence satisfy its smaller load estimate. -/

namespace MultiTotal.Inputs

open Finset Graph TotalColoring.Host
open scoped Classical

variable {V E I J : Type} [Fintype E] {P : Parts I V} {d : ℕ}

theorem weight_offset (C : Grouping P J) (G : Graph V E) (dp : 0 < d)
    (reg : ∀ x, G.deg x = d) (i : C.K) :
    weight C G d i * d ≤ (G.padOffset C.pads d i : ℝ) ∧
      (G.padOffset C.pads d i : ℝ) ≤ weight C G d i * d + 2 := by
  obtain ⟨le,lt⟩ := G.padOffset_bounds C.pads reg dp i
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have eq : weight C G d i * d * d = (G.partLoad C.pads i : ℝ) := by
    rw [weight,mul_assoc,← pow_two,div_mul_cancel₀ _ (by positivity : (d:ℝ)^2 ≠ 0)]
  constructor
  · apply le_of_mul_le_mul_right _ pos
    rw [eq]
    exact_mod_cast le
  · apply le_of_mul_le_mul_right _ pos
    rw [add_mul,eq]
    exact_mod_cast lt.le

variable [Fintype V] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a η : ℝ} (X : G.Extraction d n N m α r a β γ)
    (L : X.later.Tests)

theorem weight_small (scale : 3 * Selection.rate N n ≤ η)
    (i : (X.grouping L).K) (paired : (X.grouping L).pads.opposite i ≠ i) :
    weight (X.grouping L) G d i ≤ η := by
  have dp := X.positive
  rw [weight,Grouping.pads,G.partLoad_subParts,div_le_iff₀ (by positivity : (0:ℝ) < (d:ℝ)^2)]
  rcases i with ⟨s | j,_⟩
  · exact (paired rfl).elim
  · rw [partLoad,Nat.cast_sum]
    exact X.later_weight L scale j

end MultiTotal.Inputs
