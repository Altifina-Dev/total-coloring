import TotalColoring.KempeTotals
import TotalColoring.KempeAverages

/-! The early palette and the degree volumes determine the late totals.
Balance converts these totals into bounds for every colour and for the
sum of absolute discrepancies across both palettes. -/

namespace TotalColoring.Oriented.System.Classes

open Finset
open scoped Classical

variable {V C E : Type} {K : SimpleGraph V} [Fintype V] [DecidableRel K.Adj]
    [Fintype C] [Fintype E] {d : ℕ} {S T : Finset V} {parts : Finset (Finset V)}
    (M : Classes K C) (A : Classes M.remainder E) (full : A.covers)
    (bal : Kempe.Balanced A parts) (pos : 0 < Fintype.card E)
    (card : Fintype.card C + Fintype.card E = d + 2)
    (hs : S ∈ parts)

section Boundary

variable {b t r bound : ℝ} (vol : volume K S = b * d) (nn : 0 ≤ b)
    (early : (Fintype.card C : ℝ) * b - r ≤ ∑ c, M.count c S)
    (slack : r ≤ (Fintype.card E : ℝ) * (t - 2))

include full bal pos card hs vol nn early slack

theorem late_count_bound (c : E) : A.count c S ≤ b + t := by
  have colors : (Fintype.card C : ℝ) + Fintype.card E = d + 2 := by exact_mod_cast card
  have p : 0 < (Fintype.card E : ℝ) := by exact_mod_cast pos
  have average : (∑ e, A.count e S) / Fintype.card E ≤ b + t - 2 := by
    apply (div_le_iff₀ p).mpr
    linarith only [M.total_count A full S, vol, nn, early, slack,
      congrArg (fun z : ℝ => z * b) colors]
  linarith only [average, (abs_le.mp (bal.count_average pos hs c)).2]

theorem join_count_bound (room : b + t ≤ bound) (old : ∀ c, M.count c S ≤ bound)
    (c : C ⊕ E) : (M.join A).count c S ≤ bound := by
  cases c with
  | inl c => exact old c
  | inr c => exact (M.late_count_bound A full bal pos card hs vol nn early slack c).trans room

end Boundary

section Discrepancy

variable (ht : T ∈ parts)
    (vol : volume K S - volume K T = (d : ℝ) * ((S.card : ℝ) - T.card))

include full card vol in
theorem late_discrepancy_total :
    |∑ c, A.discrepancy S T c| ≤ |∑ c, M.discrepancy S T c| + 2 * |(S.card : ℝ) - T.card| := by
  calc
    _ = |- (∑ c, M.discrepancy S T c) + -2 * ((S.card : ℝ) - T.card)| := by
      congr 1
      linarith only [M.total_discrepancy A full S T vol card]
    _ ≤ _ := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_neg, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

include full bal pos card hs ht vol

theorem join_discrepancy_sum :
    ∑ c, |(M.join A).discrepancy S T c| ≤
      (∑ c, |M.discrepancy S T c|) + |∑ c, M.discrepancy S T c| +
        2 * |(S.card : ℝ) - T.card| + 4 * Fintype.card E := by
  rw [Fintype.sum_sum_type]
  simp only [join_discrepancy_inl, join_discrepancy_inr]
  linarith only [bal.discrepancy_sum pos hs ht, M.late_discrepancy_total A full card vol]

theorem join_discrepancy_bound {K₀ : ℝ} (five : 5 ≤ K₀)
    (old : ∀ c, |M.discrepancy S T c| ≤ K₀)
    (small : |∑ c, M.discrepancy S T c| + 2 * |(S.card : ℝ) - T.card| ≤ Fintype.card E)
    (c : C ⊕ E) : |(M.join A).discrepancy S T c| ≤ K₀ := by
  cases c with
  | inl c => exact old c
  | inr c =>
    have late := (M.late_discrepancy_total A full card vol).trans small
    exact (bal.discrepancy_five pos hs ht late c).trans five

end Discrepancy
end TotalColoring.Oriented.System.Classes
