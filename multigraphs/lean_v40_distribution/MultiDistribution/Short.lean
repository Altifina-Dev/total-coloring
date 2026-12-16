import MultiDistribution.Rates
import MultiDistribution.SmallY

/-! Fewer than six low exterior vertices occur in the possible
obstruction. This also bounds the total number of changed vertices. -/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical

variable {V E I C : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype I]
  {G : Graph V E} {P : Layer G I} {Q : Copies P C} {Z : Cells Q} {R : Budget Q}

theorem Comparison.five (h : Comparison Z R) (base : P.Base) (q : Q.Valid)
    (v : Z.Valid) (fits : R.Fits) (J : Finset I) (X : Finset V) (region : Region Q J X)
    (cheap : cut G Q.H (P.reps J ∪ X)/P.k ≤ 1.02)
    (narrow : (P.μ:ℝ)*X.card < 0.001*P.D) : (Z.Y X).card ≤ 5 := by
  have ysub : Z.Y X ⊆ X := sdiff_subset
  have ym := ysub.trans region.regular
  have em := Z.exceptional_sub v J X region.regular
  have few := Z.exceptional_bound v base J X region.regular cheap
  have cap : ((Z.exceptional J X).card:ℝ) ≤ 6 * P.μ := by exact_mod_cast few
  have dp : 0 < (P.D:ℝ) := by exact_mod_cast base.dp
  apply small_y G Q.H (Z.Y X) (P.reps J ∪ X) (Z.U J) (Z.exceptional J X)
    (μ := P.μ) base.kp cheap (ysub.trans subset_union_right)
  · intro x hx
    by_cases h : x ∈ Z.U J ∪ Z.Y X
    · exact mem_union_left _ h
    exact mem_union_right _ (Z.near J X (mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)))
  · intro x hx
    have le := (abs_le.mp (q.degree_error base v x (ym hx))).1
    rw [v.old x (ym hx),div_self dp.ne'] at le
    linarith only [le,fits.eps]
  · intro x hx
    have le := (abs_le.mp (h.links J X region x (mem_union_left _ (ysub hx)))).2
    linarith only [le,fits.links,h.original J X region x hx]
  · exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans fits.parallel
  · exact fun x hx y hy => q.parallel base x (ym hx) y (em hy)
  · have small : 2*inner G Z.A (Z.Y X)/P.D ≤ (0.001:ℝ) * (Z.Y X).card := by
      have count (x) (hx : x ∈ Z.Y X) : MultiTotal.Distribution.links G Z.A x (Z.Y X) ≤ (0.001:ℝ) * P.D := by
        refine (links_mult G Z.A x _ (fun y hy => v.mult x (ym hx) y (ym hy))).trans ?_
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ysub))
          (Nat.cast_nonneg _)).trans narrow.le
      have total := sum_le_sum count
      rw [links_inner,sum_const,nsmul_eq_mul] at total
      rw [div_le_iff₀ dp]
      linarith only [total]
    have le := (abs_le.mp (h.induced J X region)).2
    rw [mul_div_assoc] at small ⊢
    linarith only [le,small,Nat.cast_nonneg (α := ℝ) (Z.Y X).card,
      mul_le_mul_of_nonneg_right fits.eps (Nat.cast_nonneg (α := ℝ) (Z.Y X).card)]

theorem Cells.changes_bound (Z : Cells Q) (v : Z.Valid) (base : P.Base)
    (J : Finset I) (X : Finset V) (region : Region Q J X)
    (cheap : cut G Q.H (P.reps J ∪ X)/P.k ≤ 1.02) (five : (Z.Y X).card ≤ 5) :
    ((Z.changes J X).card:ℝ) ≤ P.moves := by
  have count := (card_union_le _ _).trans
    (Nat.add_le_add (Z.exceptional_bound v base J X region.regular cheap) five)
  unfold changes moves
  exact_mod_cast count

end MultiTotal.Distribution.Layer
