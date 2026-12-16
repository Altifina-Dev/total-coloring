import MultiDistribution.Rates
import MultiDistribution.Flip

/-!
For a bounded number of changed vertices compare the two cuts
directly. The multiplicity bound controls the interactions between
changed vertices in each of the two graphs.
-/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical

variable {V E I C : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype I]
  {G : Graph V E} {P : Layer G I} {Q : Copies P C} {Z : Cells Q} {R : Budget Q}
  (h : Comparison Z R) (base : P.Base) (q : Q.Valid) (v : Z.Valid) (fits : R.Fits)
  (J : Finset I) (X : Finset V) (region : Region Q J X)
  (cheap : cut G Q.H (P.reps J ∪ X)/P.k ≤ 1.02) (few : ((Z.changes J X).card:ℝ) ≤ P.moves)

include h base q v fits region cheap few

theorem Comparison.tight :
    cut G Z.A (Z.U J)/P.D ≤ R.close := by
  have kp : 0 < (P.k:ℝ) := by exact_mod_cast base.kp
  have cost := cut_distance G Q.H (Z.U J) (P.reps J ∪ X) (Z.changes J X)
    (Z.near_all J X) kp.le (fun x hx =>
      Nat.cast_le.mpr (q.current base x (Z.changes_reg v J X region.regular hx)))
  have shift : cut G Q.H (Z.U J)/P.k ≤ 1.02 + P.moves := by
    have le : (cut G Q.H (Z.U J) - cut G Q.H (P.reps J ∪ X))/P.k ≤ (Z.changes J X).card := by
      rw [div_le_iff₀ kp,mul_comm]
      linarith only [(abs_le.mp cost).1]
    rw [sub_div] at le
    linarith only [le,cheap,few]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr fits.relative)
  refine le_trans ?_ fits.tight
  linarith only [shift,(abs_le.mp (h.wall J X region)).1]

theorem Comparison.fine :
    |cut G Q.H (P.reps J ∪ X)/P.k - cut G Z.A (P.reps J ∪ X)/P.D| ≤ R.fine := by
  have en : 0 ≤ P.extra := by unfold extra moves; positivity
  have sub := Z.changes_reg v J X region.regular
  have bound (x) (hx : x ∈ Z.changes J X) :
      MultiTotal.Distribution.links G Q.H x (Z.changes J X)/P.k + MultiTotal.Distribution.links G Z.A x (Z.changes J X)/P.D ≤ P.extra := by
    have le := mul_le_mul_of_nonneg_left few (Nat.cast_nonneg (α := ℝ) P.μ)
    have one := links_mult G Q.H x _ (fun y hy => q.parallel base x (sub hx) y (sub hy))
    have two := links_mult G Z.A x _ (fun y hy => v.mult x (sub hx) y (sub hy))
    exact add_le_add (div_le_div_of_nonneg_right (one.trans le) (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right (two.trans le) (Nat.cast_nonneg _))
  have delta := flip_bound G Z.A Q.H base.dp base.kp q.en fits.ln en
    (Z.U J) (P.reps J ∪ X) (Z.changes J X) (Z.near_all J X)
    (fun x hx => q.degree_error base v x (sub hx))
    (fun x hx => h.links J X region x (Z.changes_sub J X hx)) bound
  have total := delta.trans (mul_le_mul_of_nonneg_left few
    (show 0 ≤ Q.ε + 2 * R.l + P.extra by linarith only [q.en,fits.ln,en]))
  have start := (h.wall J X region).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (h.tight base q v fits J X region cheap few)) q.en))
  unfold Budget.fine
  rw [abs_le]
  obtain ⟨a,b⟩ := abs_le.mp start
  obtain ⟨c,d⟩ := abs_le.mp total
  constructor <;> linarith only [a,b,c,d]

end MultiTotal.Distribution.Layer
