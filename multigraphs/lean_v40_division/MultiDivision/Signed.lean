import MultiDivision.Averages
import MultiGroup.Signed

/-! Signed incidence counts of paired unreplaced parts, with the
same integer offset in every late color. -/

namespace MultiTotal.Graph

open Finset
noncomputable section

variable {V E C : Type} {G : Graph V E}

namespace Painting

def offset (A : G.Painting C) (S T : Finset V) (s : ℤ) (i : C) : ℤ :=
  (A.coverage S i : ℤ) - A.coverage T i - s

theorem offset_total [Fintype E] [Fintype C] (A : G.Painting C) (S T : Finset V)
    (s : ℤ) {bA bB : ℕ} (left : ∑ x ∈ S, G.deg x = bA) (right : ∑ x ∈ T, G.deg x = bB) :
    (∑ i, A.offset S T s i) = MultiTotal.Group.signedLate (Fintype.card C) bA bB s := by
  unfold offset MultiTotal.Group.signedLate
  rw [sum_sub_distrib,sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,A.coverage_total,
    A.coverage_total,left,right,sum_const,card_univ,nsmul_eq_mul]

end Painting

namespace PairedParts.Balanced

variable {A : G.Painting C} {F : PairedParts V} {S : Finset V}

theorem offset_range (h : F.Balanced A) (hs : S ∈ F.parts) (s : ℤ) (i j : C) :
    A.offset S (F.mate S) s i ≤ A.offset S (F.mate S) s j + 2 := by
  unfold Painting.offset
  have := h.2 S hs i j
  omega

variable [Fintype E] [Fintype C] {bA bB : ℕ}

theorem offset_mean (h : F.Balanced A) (hs : S ∈ F.parts)
    (s : ℤ) (left : ∑ x ∈ S, G.deg x = bA) (right : ∑ x ∈ F.mate S, G.deg x = bB)
    (i : C) :
    |(A.offset S (F.mate S) s i : ℝ) -
      (MultiTotal.Group.signedLate (Fintype.card C) bA bB s : ℝ) / Fintype.card C| ≤ 2 := by
  rw [← A.offset_total S (F.mate S) s left right,Int.cast_sum]
  exact range_average (fun j => (A.offset S (F.mate S) s j : ℝ))
    (fun j k => by exact_mod_cast h.offset_range hs s j k) i

theorem offset_abs (h : F.Balanced A) (hs : S ∈ F.parts)
    (s : ℤ) (left : ∑ x ∈ S, G.deg x = bA) (right : ∑ x ∈ F.mate S, G.deg x = bB) :
    (∑ i, |A.offset S (F.mate S) s i|) ≤
      max (Fintype.card C : ℤ) |MultiTotal.Group.signedLate (Fintype.card C) bA bB s| := by
  rw [← A.offset_total S (F.mate S) s left right]
  exact range_two _ (h.offset_range hs s)

end PairedParts.Balanced
end
end MultiTotal.Graph
