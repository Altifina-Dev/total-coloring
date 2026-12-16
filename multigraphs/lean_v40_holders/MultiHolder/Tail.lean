import MultiHolder.Tally
import TotalColoring.RouteTails

/-! Claim 10.3 at any positive cutoff up to the light threshold.
The event, color, cutoff and part are fixed independently of the
choice of forced path and round. -/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    [Fintype C] [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}
    {τ₀ θ ν a L δ E m H w : ℝ}

def overload (c : C) (u : Z → ℝ) (ν : ℝ) (x : Run P R) : Prop :=
  ν / 2 < ∑ q, if W.schedule.selected R x q then W.realCharge c u q else 0

theorem light_tail (cal : W.process.recipe.calibrated B)
    (numbers : W.TailNumbers τ₀ θ ν a L δ E m H) (c : C)
    (entry : ∀ x ∈ W.real, ∀ y ∈ W.real, W.matrix c x y ≤ τ₀ / W.degree)
    (u : Z → ℝ) (hu : ∀ x, 0 ≤ u x) (cap : ∀ x, u x ≤ w)
    (mass : ∑ x ∈ W.real, u x ≤ a * W.degree) (pos : 0 < w) (le : w ≤ θ) :
    B.source.law.prob (W.overload c u ν) ≤ W.epsilon * w / (100 * W.budgetConstant) ∧
    ∀ p i, (B.force p i).source.law.prob (W.overload c u ν) ≤
      W.epsilon * w / (100 * W.budgetConstant) := by
  let M := fun j => 8 * W.sigma j * L / W.stage j
  have mn (j) : 0 ≤ M j := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (W.inc j).1) numbers.cost.limit) (W.stage_pos j).le
  have ms : ∑ j, M j ≤ m := (W.limit_sum _ numbers.cost.limit).trans numbers.sum
  have err := W.risk_sum numbers.cost pos.le
  have size := (mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 2)).trans numbers.ordered
  have tiny := (mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 2)).trans numbers.tiny
  have costs (j) := W.matrix_cost j c cal numbers.cost entry u hu cap pos.le mass size
  have bounds (q) : 0 ≤ W.realCharge c u q ∧ W.realCharge c u q ≤ 2 * w := by
    unfold realCharge
    split
    · refine ⟨sum_nonneg (fun x _ => hu x),?_⟩
      have count : (W.graph.ends q ∩ W.real).card ≤ 2 := by
        refine (card_le_card inter_subset_left).trans ?_
        rw [W.ends q]
        exact card_le_two
      refine (sum_le_sum (s := W.graph.ends q ∩ W.real) (fun x _ => cap x)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) pos.le
    exact ⟨le_rfl,by positivity⟩
  constructor
  · rcases isEmpty_or_nonempty P with none | p
    · have nv := numbers.pos
      have ep := W.epsilon_pos
      have bp := W.budget_nn
      have bad (x) : ¬ W.overload c u ν x := by
        simp [overload,not_lt]
        positivity
      simpa only [Law.prob,bad,ite_false,sum_const_zero] using
        (by positivity : 0 ≤ W.epsilon * w / (100 * W.budgetConstant))
    refine contact_linear_bound pos le numbers.scale ?_ numbers.exp err
    exact W.process.tests.ordinary_selected B _ (Classical.choice p) W.first M pos numbers.pos bounds mn numbers.hm
      ms numbers.hh numbers.half tiny (fun j => W.ordinary_cost cal (Classical.choice (costs j)))
  intro p i
  refine contact_linear_bound pos le numbers.scale ?_ numbers.exp err
  exact W.process.tests.selected_tail B _ p i M pos numbers.pos bounds mn numbers.hm
    ms numbers.hh numbers.half tiny (fun j => W.cost_tail cal (Classical.choice (costs j)) p i)

end
end TotalColoring.Selection.VacancyData
