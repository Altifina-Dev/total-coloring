import MultiBalance.Regional
import MultiBalance.StripPainting
import MultiBalance.Estimates

/-! At any set of representatives the total number of misses is
a property of the union. Balanced coverages of two paired sets
control the range of the signed discrepancy. -/

namespace MultiTotal.GroupBalance

open Finset Graph
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {r : ℕ} (A B : G.Painting (Fin r))

def missed (S : Finset V) (i : Fin r) := (S.filter fun x => ¬ A.hit i x).card

def score (L R : Finset V) (i : Fin r) :=
  (A.coverage L i:ℝ) - A.coverage R i - ((L.card:ℝ) - R.card)

theorem covered (S : Finset V) (i : Fin r) :
    A.coverage S i + missed A S i = S.card :=
  card_filter_add_card_filter_not _

theorem score_eq (L R : Finset V) (i : Fin r) :
    score A L R i = (missed A R i:ℝ) - missed A L i := by
  have row (S) : (A.coverage S i:ℝ) + missed A S i = S.card := by
    exact_mod_cast covered A S i
  unfold score
  linarith only [row L,row R]

variable [Fintype E]

theorem miss_total (S : Finset V) :
    (∑ i, missed B S i) = ∑ x ∈ S, A.freeCount x := by
  simp only [missed, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simpa only [Painting.freeCount,card_filter] using B.miss_total_eq A x

theorem score_total (L R : Finset V) :
    (∑ i, score B L R i) = ∑ i, score A L R i := by
  simp only [score, sum_sub_distrib, ← Nat.cast_sum]
  rw [B.coverage_total_eq A L,B.coverage_total_eq A R]

theorem balanced_score (F : PairedParts V) (good : F.Balanced B)
    (L R : Finset V) (left : L ∈ F.parts) (right : F.mate L = R) {t : ℝ}
    (cap : |∑ i, score A L R i| ≤ t) (small : t < r) :
    (∀ i, |score B L R i| ≤ 2) ∧ (∑ i, |score B L R i|) ≤ r ∧
      |∑ i, score B L R i| ≤ t := by
  have total : |∑ i, score B L R i| ≤ t := by rw [score_total A B]; exact cap
  have diff (i j) : (B.coverage L i:ℤ) - B.coverage R i ≤
      (B.coverage L j:ℤ) - B.coverage R j + 2 := by
    rw [← right]
    exact good.2 L left i j
  have h := Stage.signed_range (B.coverage L) (B.coverage R) L.card R.card
    (fun _ => card_filter_le _ _) diff (total.trans_lt small)
  exact ⟨h.1,h.2,total⟩

theorem score_sum (L R : Finset V) :
    (∑ i, |score B L R i|) ≤ (∑ x ∈ L, (A.freeCount x:ℝ)) +
      ∑ x ∈ R, (A.freeCount x:ℝ) := by
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← miss_total A B, ← miss_total A B,
    Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [score_eq]
  have a := Nat.cast_nonneg (α := ℝ) (missed B L i)
  have b := Nat.cast_nonneg (α := ℝ) (missed B R i)
  exact abs_le.mpr ⟨by linarith only [a,b],by linarith only [a,b]⟩

end
end MultiTotal.GroupBalance
