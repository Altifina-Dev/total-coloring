import TotalColoring.FlowBoundary
import TotalColoring.KempeBoundary

/-! Reserve the late colors against the total boundary error.
The physical edge volume is exactly the original load on each part. -/

namespace TotalColoring.Host.Parts.AfterBoundary

open Finset Oriented.System
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ : ℝ} {d r p : ℕ}
    {E : Oriented.System.Classes (P.physical G L d) (Fin r)}
    (h : P.AfterBoundary G γ E) (N : Oriented.System.Classes E.remainder (Fin p))
    (full : N.covers)
    (bal : Kempe.Balanced N (P.familyImage (.inl : V ↪ P.Vertex G L d)))
    (card : r + p = d + 2) (reserve : γ * d ≤ p)

include h N full bal card reserve

theorem late (i : I) (c : Fin p) :
    N.count c (P.originalPart G L d i) ≤ (P.load G i : ℝ) / d + (d:ℝ)^((19:ℝ)/20) := by
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr h.dp
  have left := mul_pos h.gp dp
  have pp : 0 < p := Nat.cast_pos.mp (left.trans_le reserve)
  have right : 0 ≤ (d:ℝ)^((19:ℝ)/20) - 2 :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (d:ℝ)^((19:ℝ)/10)).trans h.slack) left
  refine E.late_count_bound N full bal (by simpa using pp) ?_
    (P.image_mem _ i) ?_ (by positivity) ?_ ?_ c
    (S := P.originalPart G L d i) (d := d) (r := (d:ℝ)^((19:ℝ)/10))
  · simpa only [Fintype.card_fin] using card
  · rw [P.physical_volume G L d i, div_mul_cancel₀ _ dp.ne']
  · rw [Fintype.card_fin]
    linarith only [(abs_le.mp (h.total i)).1]
  · rw [Fintype.card_fin]
    exact h.slack.trans (mul_le_mul_of_nonneg_right reserve right)

theorem join_ordinary (i : I) (fixed : P.opposite i = i) (c : Fin r ⊕ Fin p) :
    (E.join N).count c (P.originalPart G L d i) ≤
      (P.load G i : ℝ) / d + (d:ℝ)^((19:ℝ)/20) := by
  cases c with
  | inl c => exact (h.ordinary i fixed c).trans (add_le_add le_rfl h.room)
  | inr c => exact h.late N full bal card reserve i c

theorem join_all (i : I) (c : Fin r ⊕ Fin p) :
    (E.join N).count c (P.originalPart G L d i) ≤
      2 * ((P.load G i : ℝ) / d) + (d:ℝ)^((19:ℝ)/20) := by
  cases c with
  | inl c => exact (h.all i c).trans (add_le_add le_rfl h.room)
  | inr c =>
    refine (h.late N full bal card reserve i c).trans (add_le_add ?_ le_rfl)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

end TotalColoring.Host.Parts.AfterBoundary
