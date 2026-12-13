import TotalColoring.ScoreMoments
import TotalColoring.SelectionLocalMask
import TotalColoring.ScreenOutcome

/-! The second relation checks other routes through a shared physical
vertex or jump, and routes ending in the same terminal core. Bound
its total live mass by the walk and reservoir estimates. -/

namespace TotalColoring.Oriented.System.Zones

open Finset Selection
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {S : Finset V} {n R : ℕ} {T τ b : ℝ} {D : System C S n T τ}
    (Z : D.Zones b) (W : VacancyData (Trial V C n) (Site V C n) C R)
    {B : BitTable (Trial V C n) R}

theorem inspection_mass (dom : ∀ q, W.weight q ≤ full S D.weights q)
    (p : Trial V C n) :
    ∑ q ∈ Z.inspect p, W.weight q ≤ 1 + (D.interaction + b * Z.cap p) := by
  let U := encounters p
  let V' := Z.sameEnd p
  have nn (q : Trial V C n) := (W.weights q).1
  have upper : (∑ q ∈ U ∪ V', W.weight q) ≤
      (∑ q ∈ U, W.weight q) + (∑ q ∈ V', W.weight q) :=
    (le_add_of_nonneg_right (sum_nonneg (s := U ∩ V') (fun q _ => nn q))).trans_eq
      sum_union_inter
  have hit : ∑ q ∈ U, W.weight q ≤ D.interaction :=
    (sum_le_sum (fun q _ => dom q)).trans (D.encounter_bound p)
  have last : ∑ q ∈ V', W.weight q ≤ b * Z.cap p :=
    (sum_le_sum (fun q _ => dom q)).trans (Z.zone_weight p)
  have le := upper.trans (add_le_add hit last)
  change ∑ q ∈ insert p (U ∪ V'), W.weight q ≤ _
  by_cases hp : p ∈ U ∪ V'
  · rw [insert_eq_of_mem hp]
    exact le.trans (le_add_of_nonneg_left zero_le_one)
  · rw [sum_insert hp]
    exact add_le_add (W.weights p).2 le

theorem price_bound (hB : W.process.recipe.calibrated B)
    (dom : ∀ q, W.weight q ≤ full S D.weights q)
    (roots : ∀ y, Z.core y = ∅ ∨ y ∈ Z.core y)
    (small : ∀ p, 1 + (D.interaction + b * Z.cap p) ≤ 6 * W.degree)
    (Y : Finset (Site V C n)) (hy : Y ⊆ W.real) (size : (Y.card : ℝ) ≤ W.degree)
    (k : ℕ) :
    B.source.law.avg (fun x =>
      |W.score (Z.kept W) Y x - B.source.law.avg (W.score (Z.kept W) Y)| ^ (2 * k)) ≤
      W.momentPrice (12 * W.budgetConstant) k := by
  refine W.score_moment (Z.kept W) Y Z.inspect hB (Z.retained W) hy size
    (Z.final_rule W) (fun q p => ⟨Z.inspect_symm roots q p, Z.inspect_symm roots p q⟩)
    le_rfl ?_ k
  intro p
  have pos := W.positive
  have nn := W.budget_nn
  refine (W.pair_charge hB _).trans ((mul_le_mul_of_nonneg_left
    ((Z.inspection_mass W dom p).trans (small p)) (by positivity)).trans_eq ?_)
  field_simp
  ring

theorem moment_budget {I : Type} (hB : W.process.recipe.calibrated B)
    (dom : ∀ q, W.weight q ≤ full S D.weights q)
    (roots : ∀ y, Z.core y = ∅ ∨ y ∈ Z.core y)
    (small : ∀ p, 1 + (D.interaction + b * Z.cap p) ≤ 6 * W.degree)
    (Y : I → Finset (Site V C n))
    (sets : ∀ i, Y i ⊆ W.real ∧ ((Y i).card : ℝ) ≤ W.degree)
    {k : ℕ} {err : ℝ} (check : W.momentPrice (12 * W.budgetConstant) k ≤
      err * (2 * W.epsilon / 3) ^ (2 * k)) :
    W.MomentBudget B (Z.kept W) Y err := by
  intro i
  have pos := W.epsilon_pos
  exact ⟨k, _, by positivity, le_rfl,
    (Z.price_bound W hB dom roots small (Y i) (sets i).1 (sets i).2 k).trans check⟩

end
end TotalColoring.Oriented.System.Zones
