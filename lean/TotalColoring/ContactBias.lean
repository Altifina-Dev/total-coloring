import TotalColoring.ContactClamp
import TotalColoring.ContactHistoryMoment
import TotalColoring.ContactReach

/-! Compare the mean of a function of earlier selections under the
original and forced laws. Couple them by setting one bit. Every changed
selection must be reachable through the open paths of the forced run. -/

namespace TotalColoring.Selection.VacancyData

open Finset BitTable
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}
    (p : P) (i : Fin R) {n : ℕ} (f : Run P R → ℝ) (w : P → ℝ) {a : ℝ}

def impact (n : ℕ) (x y : Run P R) : ℝ :=
  ∑ q, if Link W.schedule.adj (W.schedule.either (x, y)) n p q then 1 else 0

def impactBound (n : ℕ) :=
  (2 + (n + 1 : ℝ)) * (12 * W.budgetConstant + 2 + (n + 1 : ℝ)) ^ n

theorem impact_avg (hB : W.process.recipe.calibrated B) (n : ℕ) :
    let μ := (B.force p i).source.law
    B.source.law.avg (fun x => μ.avg (W.impact p n (clamp p i x))) ≤ W.impactBound n := by
  intro μ
  rw [← B.clamp_avg p i (fun x => μ.avg (W.impact p n x))]
  refine le_trans (le_of_eq ?_) (W.force_reach hB p i n)
  change μ.avg (fun x => μ.avg (W.impact p n x)) =
    (μ.tensor μ).avg (fun z => W.impact p n z.1 z.2)
  simp only [Law.avg, Law.tensor, sum_product, mul_sum, mul_assoc]

theorem clamp_change (sensitive : W.schedule.Sensitive n f w)
    (nn : 0 ≤ a) (cap : ∀ q, w q ≤ a) (x y : Run P R) :
    f (clamp p i x) - f x ≤ a * W.impact p (2 * n) (clamp p i x) y := by
  let live := W.schedule.either (clamp p i x, y)
  have covers : W.schedule.Covers live (clamp p i x) x := by
    intro q h
    apply Or.inl
    by_cases hq : q = p
    · subst q
      exact clamp_live p i x
    · rcases h with left | right
      · exact left
      · change W.schedule.opened q (clamp p i x q)
        rw [clamp_other p i x q hq]
        exact right
  refine (le_abs_self _).trans ((sensitive (clamp p i x) x).trans ?_)
  rw [impact, mul_sum]
  apply sum_le_sum
  intro q _
  by_cases hit : Link W.schedule.adj live (2 * n) p q
  · rw [ite_eq_left hit, mul_one]
    split
    · exact cap q
    · exact nn
  · have eq := W.schedule.selected_local n live (clamp p i x) x covers q
      (fun r hr => clamp_other p i x r (by
        rintro rfl
        exact hit (hr.reverse W.schedule.symm)))
    rw [ite_eq_right (not_not.mpr eq), ite_eq_right hit, mul_zero]

theorem forced_mean (hB : W.process.recipe.calibrated B) (sensitive : W.schedule.Sensitive n f w)
    (nn : 0 ≤ a) (cap : ∀ q, w q ≤ a) :
    (B.force p i).source.law.avg f ≤
      B.source.law.avg f + a * W.impactBound (2 * n) := by
  let μ := (B.force p i).source.law
  rw [B.clamp_avg, add_comm, ← sub_le_iff_le_add, ← Law.avg_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (W.impact_avg p i hB (2 * n)) nn)
  rw [← Law.avg_mul]
  apply Law.avg_le
  intro x
  rw [← Law.avg_mul, ← μ.avg_const (f (clamp p i x) - f x)]
  exact μ.avg_le (W.clamp_change p i f w sensitive nn cap x)

end
end TotalColoring.Selection.VacancyData
