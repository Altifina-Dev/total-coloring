import TotalColoring.StagesSides

/-! The two side sizes and the number of directed boundary incidences
use the same offset. A paired part contributes fewer than d connectors. -/

namespace TotalColoring.Host.Parts

open Finset SimpleGraph Restore
open scoped Classical

variable {V I : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype V] {L : ℝ} {d : ℕ}

theorem size_sides (reg : G.IsRegularOfDegree d) (r : Ready L d)
    (h : P.Bounds G d L) (i : I) :
    (P.longSet G L d i).card = sideOrder L d ∧
    (P.shortSet G L d i).card ≤ sideOrder L d ∧
    900 * L * d ≤ ((P.shortSet G L d i).card : ℝ) ∧
    (P.shortSet G L d i).card + P.offset G d i = (P.longSet G L d i).card := by
  have data := P.prescribed_data G r reg h i
  have short := P.short_size G r h i
  simp only [longSet, shortSet, card_map, card_univ]
  refine ⟨data.long, ?_, data.short_lower r short, ?_⟩
  · rw [short]
    exact (Nat.sub_le _ _).trans_eq data.long
  · rw [short, Nat.sub_add_cancel (data.le r)]

variable [Fintype I]

noncomputable def rowsAt (L : ℝ) (d : ℕ) (x : P.Vertex G L d) :=
  (P.base G L d).neighborFinset x

theorem arcs_total (reg : G.IsRegularOfDegree d) (r : Ready L d)
    (h : P.Bounds G d L) (i : I) :
    (arcs (P.longSet G L d i) (P.rowsAt G L d)).card = P.offset G d i * d := by
  rw [arcs_card, longSet, sum_map, sum_map, ← (P.prescribed_data G r reg h i).total]
  refine sum_congr rfl fun x _ => ?_
  rw [rowsAt, card_neighborFinset_eq_degree]
  exact P.base_long G i x

theorem imbalance_inputs (reg : G.IsRegularOfDegree d) (r : Ready L d)
    (h : P.Bounds G d L) (i : I) (paired : P.opposite i ≠ i) {s : ℝ}
    (load : (P.load G i : ℝ) ≤ L / s * (d : ℝ) ^ 2) :
    |((P.longSet G L d i).card : ℝ) - (P.shortSet G L d i).card| ≤ L / s * d + 2 ∧
    ((arcs (P.longSet G L d i) (P.rowsAt G L d)).card : ℝ) ≤ L / s * (d : ℝ) ^ 2 + d := by
  have few : Fintype.card (P.Port G d i) < d := by
    simp only [Fintype.card_prod, Fintype.card_fin, factor, paired, ↓reduceIte, one_mul]
    exact Nat.mod_lt _ r.pos
  have cap : (P.offset G d i : ℝ) * d ≤ L / s * (d : ℝ) ^ 2 + d := by
    rw [← Nat.cast_mul, ← P.load_ports G reg i, Nat.cast_add]
    exact add_le_add load (Nat.cast_le.mpr few.le)
  refine ⟨?_, by rw [P.arcs_total G reg r h i, Nat.cast_mul]; exact cap⟩
  have eq := (P.size_sides G reg r h i).2.2.2
  rw [← eq, Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
  have dp : (0 : ℝ) < d := by exact_mod_cast r.pos
  apply le_of_mul_le_mul_right _ dp
  linarith only [cap, dp]

end TotalColoring.Host.Parts
