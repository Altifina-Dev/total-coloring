import MultiDistribution.Fine
import MultiDistribution.Region

/-! The miss weight of the expanded cores absorbs the comparison
error and the regular vertices in the original odd-cut bound. -/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical

variable {V E I C : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype I]
  {G : Graph V E} {P : Layer G I} {Q : Copies P C} {Z : Cells Q} {R : Budget Q}
  {J : Finset I} {X : Finset V}

theorem Located.contradiction (h : Located Q J X) (base : P.Base) (q : Q.Valid) (v : Z.Valid)
    (fits : R.Fits) (compare : Comparison Z R)
    (few : ((Z.changes J X).card:ℝ) ≤ P.moves) : False := by
  have region := h.region base fits compare
  have cheap := h.small fits
  have fine := compare.fine base q v fits J X region cheap few
  have original := compare.odd J X region h.odd
  have cover : X ⊆ Z.high J ∪ Z.changes J X := by
    intro x hx
    by_cases hw : x ∈ Z.high J
    · exact mem_union_left _ hw
    by_cases hl : x ∈ Z.allHigh
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _
        (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,hl⟩,hw⟩)))
    exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hx,hl⟩))
  have size : (X.card:ℝ) ≤ R.h + P.moves := by
    have le : (X.card:ℝ) ≤ (Z.high J).card + ((Z.changes J X).card:ℝ) :=
      by exact_mod_cast (card_le_card cover).trans (card_union_le _ _)
    exact le.trans (add_le_add (compare.high J X region) few)
  have size' := div_le_div_of_nonneg_right size (Nat.cast_nonneg (α := ℝ) P.D)
  have room : 1 / (8 * (P.μ:ℝ)) ≤ 0.25 * P.volume J := by
    have mp := base.mp
    calc
      _ = 0.25 * (1 / (2 * (P.μ:ℝ))) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.low base compare) (by norm_num)
  let c := cut G Q.H (P.reps J ∪ X)
  have factor : c/P.k - 2/(P.n:ℝ) ≤ P.r * c := by
    have le : c/P.k ≤ 2 := cheap.trans (by norm_num)
    have loss := div_le_div_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) P.n)
    rw [r,div_mul_eq_mul_div,sub_mul,one_mul,sub_div,one_div,mul_comm _ c,← div_eq_mul_inv,
      div_right_comm]
    exact sub_le_sub_left loss _
  have low : 1 - P.volume J - (X.card:ℝ)/P.D - R.fine ≤ c/P.k := by
    unfold c
    linarith only [original,(abs_le.mp fine).1]
  have fail := h.cheap
  change P.r * c + 1.25 * P.volume J + (X.card:ℝ)/P.n < 1 at fail
  linarith only [factor,low,fail,room,fits.room,size',
    div_nonneg (Nat.cast_nonneg (α := ℝ) X.card) (Nat.cast_nonneg P.n)]

end MultiTotal.Distribution.Layer
