import TotalColoring.BalanceData
import TotalColoring.BalanceInterval
import TotalColoring.KempeAverages
import TotalColoring.KempeTotals

/-! A signed count is a nonnegative integer. Subtracting the size
of the positive part recovers the discrepancy used in the paper. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical

variable {V C : Type} {G : SimpleGraph V} {A : Classes G C}
    {fine coarse : Finset (Finset V)} {flip : V → Prop} {S T : Finset V}

theorem score_eq [DecidableEq V] (A : Classes G C) (c : C)
    (sep : Disjoint S T) (left : ∀ x ∈ S, ¬flip x) (right : ∀ x ∈ T, flip x) :
    (score A flip (S ∪ T) c : ℝ) - S.card = A.discrepancy S T c := by
  have l : S.filter (signed flip (used A c)) = S.filter (used A c) :=
    filter_congr (fun x hx => by simp [signed, left x hx])
  have r : T.filter (signed flip (used A c)) = T.filter (fun x => ¬used A c x) :=
    filter_congr (fun x hx => by simp [signed, right x hx])
  have count := card_filter_add_card_filter_not (s := T) (used A c)
  have both := congrArg (Nat.cast (R := ℝ)) count
  rw [Nat.cast_add] at both
  rw [score, filter_union, card_union_of_disjoint
    (sep.mono (filter_subset _ _) (filter_subset _ _)), l, r, Nat.cast_add,
    Classes.discrepancy, ← count_cast, ← count_cast]
  unfold Kempe.count
  linarith only [both]

variable [Fintype C]

theorem Smooth.limit [DecidableEq V] (good : Smooth A fine coarse flip) (mem : S ∪ T ∈ coarse)
    (sep : Disjoint S T) (left : ∀ x ∈ S, ¬flip x) (right : ∀ x ∈ T, flip x)
    (small : |∑ c, A.discrepancy S T c| < Fintype.card C) :
    (∀ c, |A.discrepancy S T c| ≤ 2) ∧ ∑ c, |A.discrepancy S T c| ≤ Fintype.card C := by
  have eq (c) := score_eq A c sep left right
  simp_rw [← eq] at small ⊢
  exact interval _ _ (good.2 _ mem) small

theorem Smooth.row (good : Smooth A fine coarse flip) (hs : S ∈ fine)
    (pos : 0 < Fintype.card C) {u : ℝ} (le : ∑ c, A.count c S ≤ u) (c : C) :
    A.count c S ≤ 2 + u / Fintype.card C := by
  have hi := (abs_le.mp (good.1.count_average pos hs c)).2
  exact le_trans (sub_le_iff_le_add.mp hi) (add_le_add le_rfl
    (div_le_div_of_nonneg_right le (by positivity)))

theorem discrepancy_total [Fintype V] [DecidableRel G.Adj]
    (A B : Classes G C) (a : A.covers) (b : B.covers) (S T : Finset V) :
    (∑ c, A.discrepancy S T c) = ∑ c, B.discrepancy S T c := by
  simp only [Classes.discrepancy, sum_sub_distrib, A.count_of_cover a, B.count_of_cover b]

end TotalColoring.Kempe
