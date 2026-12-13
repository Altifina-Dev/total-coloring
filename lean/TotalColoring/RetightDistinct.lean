import TotalColoring.Prepared

/-! An enlarged tight side cannot equal its own opposite. Trim it to
at most d vertices and apply the first density gap. The total deficit
from the original side and the removed vertices is too small. -/

namespace TotalColoring

open Finset Extraction Host
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {μ w L r ε : ℝ} {σ α : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}

private theorem no_second_ordinary {S X : Finset V}
    (first : FirstFamily G d w μ A) (reg : G.IsRegularOfDegree d)
    (hd : 0 < d) (wp : 0 < w) (ep : 0 < ε) (small : 6*ε ≤ 1) (tiny : ε ≤ w^2)
    (away : Disjoint S (covered A)) (tight : TightBounds G d μ ε X S S) : False := by
  obtain ⟨U,sub,count⟩ := exists_subset_card_eq (min_le_left S.card d)
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have cap : U.card ≤ d := by rw [count]; exact min_le_right _ _
  have half : (d:ℝ)/2 ≤ U.card := by
    rw [count,Nat.cast_min,le_min_iff]
    exact ⟨by linarith only [(abs_le.mp tight.size).1,mul_le_mul_of_nonneg_right small dp.le],
      by linarith only [dp]⟩
  have missing : ((S \ U).card : ℝ) ≤ 3*ε*d := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),count,Nat.cast_min]
    rcases le_total (S.card:ℝ) d with low | high
    · rw [min_eq_left low,sub_self]
      positivity
    rw [min_eq_right high]
    exact (abs_le.mp tight.size).2
  have gap := first.exterior U cap (fun T ht =>
    away.mono sub fun x hx => mem_covered.mpr ⟨T,ht,hx⟩)
  have cost : ∑ x ∈ U, ((d:ℝ) - degreeTo G S x) ≤ 2*ε*d^2 :=
    (sum_le_sum_of_subset_of_nonneg sub
      (fun x _ _ => sub_nonneg.mpr (degreeTo_le G reg S x))).trans tight.boundary
  have drop : ∑ x ∈ U, degreeTo G S x ≤
      ∑ x ∈ U, (degreeTo G U x + 3*ε*d) := by
    refine sum_le_sum fun x _ => ?_
    have split := degreeTo_union G (show Disjoint (S \ U) U from sdiff_disjoint) x
    rw [sdiff_union_of_subset sub] at split
    linarith only [split,degreeTo_le_card G (S \ U) x,missing]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at drop
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at cost
  have h₁ := mul_le_mul_of_nonneg_left half (show 0 ≤ 50*w^2*d by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr cap)
    (show 0 ≤ 3*ε*d by positivity)
  have h₃ := mul_le_mul_of_nonneg_right tiny (sq_nonneg (d:ℝ))
  have pos : 0 < w^2*(d:ℝ)^2 := by positivity
  linarith only [gap,cost,drop,h₁,h₂,h₃,pos]

theorem Prepared.tight_ne (data : Prepared G d μ w L r ε σ α K J A P parts)
    (reg : G.IsRegularOfDegree d) (hd : 0 < d) (wp : 0 < w)
    (ep : 0 < ε) (small : 6*ε ≤ 1) (tiny : ε ≤ w^2) (W : ↥P)
    (left : TightBounds G d μ ε (exteriorSet G d μ A P parts)
      (data.q W).1 (data.q W).2) : (data.q W).1 ≠ (data.q W).2 := by
  intro eq
  have sub : (data.q W).1 ⊆ enlarged G d μ A P parts W.val :=
    by rw [← (data.good W).union]; exact subset_union_left
  rw [← eq] at left
  exact no_second_ordinary data.data.pack.first reg hd wp ep small tiny
    ((data.data.avoids W.val W.property).mono_left sub) left

end
end TotalColoring
