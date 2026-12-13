import TotalColoring.ContactEstimate

/-! A changed selection affects a product of vacancy factors only
through the paths incident to its first vertex or observed by its
second vertex. For a private leaf the second test is absent. -/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}
    (j : Fin R) (c : C)

def estimateHit (x y : Z) (q : P) : ℝ :=
  (if q ∈ W.graph.incident x then 1 else 0) +
  (if y ∈ W.real ∧ q ∈ W.graph.observed y c then 1 else 0)

theorem estimateHit_nn (x y : Z) (q : P) : 0 ≤ W.estimateHit c x y q := by
  unfold estimateHit
  split_ifs <;> norm_num

private theorem factor_bounds (hB : W.process.recipe.calibrated B) (x y : Z) (z : Run P R) :
    0 ≤ W.firstFactor B j x z * W.secondFactor B j c y z ∧
    W.firstFactor B j x z * W.secondFactor B j c y z ≤ 256 / (W.epsilon ^ 2 * W.gamma) := by
  have ep := W.epsilon_pos
  have gp := W.gamma_pos
  have left : 0 ≤ W.firstFactor B j x z ∧ W.firstFactor B j x z ≤ 8 / W.epsilon := by
    have low := W.vertex_bound hB j.isLt.le x
    have pos : 0 < W.vertex B j.val x := lt_of_lt_of_le (by positivity) (low.1.trans low.2)
    unfold firstFactor
    split
    · exact ⟨by positivity, (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (low.1.trans low.2)).trans_eq (by ring)⟩
    · exact ⟨le_rfl, by positivity⟩
  have right : 0 ≤ W.secondFactor B j c y z ∧
      W.secondFactor B j c y z ≤ 32 / (W.epsilon * W.gamma) := by
    unfold secondFactor
    split
    · rename_i hy
      have low := (W.bounds hB j.isLt.le y hy c).joint
      have pos : 0 < W.combined B j.val y c := lt_of_lt_of_le (by positivity) (low.1.trans low.2)
      split
      · exact ⟨by positivity, (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (low.1.trans low.2)).trans_eq (by ring)⟩
      · exact ⟨le_rfl, by positivity⟩
    · exact ⟨zero_le_one, (le_div_iff₀ (by positivity)).mpr (by linarith only [W.small])⟩
  exact ⟨mul_nonneg left.1 right.1, (mul_le_mul left.2 right.2 right.1
    (by positivity)).trans_eq (by ring)⟩

theorem factor_change (hB : W.process.recipe.calibrated B) (x y : Z) (z z' : Run P R) :
    |W.firstFactor B j x z * W.secondFactor B j c y z -
      W.firstFactor B j x z' * W.secondFactor B j c y z'| ≤
      256 / (W.epsilon ^ 2 * W.gamma) *
        ∑ q ∈ univ.filter (fun q => ¬(W.schedule.selected j.val z q ↔
          W.schedule.selected j.val z' q)), W.estimateHit c x y q := by
  let T := univ.filter fun q => ¬(W.schedule.selected j.val z q ↔ W.schedule.selected j.val z' q)
  let t := ∑ q ∈ T, W.estimateHit c x y q
  have ep := W.epsilon_pos
  have gp := W.gamma_pos
  have nn : 0 ≤ 256 / (W.epsilon ^ 2 * W.gamma) := by positivity
  by_cases low : t < 1
  · have same (q : P) (hit : 1 ≤ W.estimateHit c x y q) :
        W.schedule.selected j.val z q ↔ W.schedule.selected j.val z' q := by
      by_contra different
      have mem : q ∈ T := mem_filter.mpr ⟨mem_univ _, different⟩
      exact (not_le_of_gt low) (hit.trans (single_le_sum (f := W.estimateHit c x y)
        (fun r _ => W.estimateHit_nn c x y r) mem))
    have unchanged (U : Finset P) (active : ∀ q ∈ U, 1 ≤ W.estimateHit c x y q) :
        W.schedule.vacant j.val U z ↔ W.schedule.vacant j.val U z' :=
      forall_congr' fun q => forall_congr' fun hq => not_congr (same q (active q hq))
    have left : W.firstFactor B j x z = W.firstFactor B j x z' := by
      apply if_congr (unchanged (W.graph.incident x) _) rfl rfl
      intro q hq
      unfold estimateHit
      rw [ite_eq_left hq]
      split <;> norm_num
    have right : W.secondFactor B j c y z = W.secondFactor B j c y z' := by
      by_cases hy : y ∈ W.real
      · unfold secondFactor
        rw [ite_eq_left hy, ite_eq_left hy]
        apply if_congr (unchanged (W.graph.observed y c) _) rfl rfl
        intro q hq
        unfold estimateHit
        rw [ite_eq_left (And.intro hy hq)]
        split <;> norm_num
      · simp only [secondFactor, hy, ite_false]
    rw [left, right, sub_self, abs_zero]
    exact mul_nonneg nn (sum_nonneg fun q _ => W.estimateHit_nn c x y q)
  · have one := W.factor_bounds j c hB x y z
    have two := W.factor_bounds j c hB x y z'
    refine le_trans ?_ (le_mul_of_one_le_right nn (le_of_not_gt low))
    rw [abs_le]
    constructor <;> linarith only [one.1, one.2, two.1, two.2]

end
end TotalColoring.Selection.VacancyData
