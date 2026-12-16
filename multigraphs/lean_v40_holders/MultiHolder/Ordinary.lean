import TotalColoring.ContactControl

/-! Claim 10.3 without a forced trial. The resampling calculation
adapts v66 ContactHistoryMoment and ContactControl to the calibrated
product law itself. Its row and root estimates have no forcing cost. -/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [DecidableEq C]
    [Fintype C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}

theorem ordinary_history (hB : W.process.recipe.calibrated B)
    (n : ℕ) (f : Run P R → ℝ) (w : P → ℝ) {a b : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ a)
    (roots : ∑ q, w q * B.source.pairRate W.schedule q ≤ b)
    (sensitive : W.schedule.Sensitive n f w) (k : ℕ) :
    B.source.law.avg (fun x =>
      |f x - B.source.law.avg f| ^ (2 * k)) ≤ W.historyPrice n a b k := by
  let D := B.source
  let mask : RouteCount.Row P := fun q => {q}
  let row : RouteCount.Row P := fun q => insert q (W.schedule.adj q)
  let L := mask :: (List.replicate (2 * n) row ++ List.replicate (2 * n) row ++ [mask])
  have len : L.length = 4 * n + 2 := by
    simp only [L, List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  have single (q : P) : ∑ r ∈ mask q, D.pairRate W.schedule r ≤ 12 * W.budgetConstant + 2 := by
    have sub : mask q ⊆ row q := singleton_subset_iff.mpr (mem_insert_self _ _)
    exact (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ =>
      (D.pair_bounds W.schedule r).1)).trans ((W.closed_budget hB q).trans (le_add_of_nonneg_right (by norm_num)))
  have cost : ∀ N ∈ L, ∀ q, ∑ r ∈ N q, D.pairRate W.schedule r ≤ 12 * W.budgetConstant + 2 := by
    intro N mem q
    simp only [L, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at mem
    rcases mem with h | ((⟨_, h⟩ | ⟨_, h⟩) | h)
    · exact h.symm ▸ single q
    · subst N
      exact (W.closed_budget hB q).trans (le_add_of_nonneg_right (by norm_num))
    · subst N
      exact (W.closed_budget hB q).trans (le_add_of_nonneg_right (by norm_num))
    · exact h.symm ▸ single q
  have nn (q : P) : 0 ≤ w q := (hw q).1
  have cap (q : P) : w q ≤ 1 := (hw q).2.trans ha.2
  have root : ∑ q, w q * D.pairRate W.schedule q ≤ b + 2 :=
    roots.trans (le_add_of_nonneg_right (by norm_num))
  have hb : 0 ≤ b + 2 := (sum_nonneg fun q _ =>
    mul_nonneg (nn q) (D.pair_bounds W.schedule q).1).trans root
  have est (z : Copies P (PathRecord R)) :
      ∑ q, Source.change f q z ^ 2 ≤ a * RouteCount.starts (W.schedule.either z) L w :=
    RouteCount.influence_sq W.schedule.adj mask mask (W.schedule.either z) (2 * n)
      w (fun q => Source.change f q z) W.schedule.symm
      (fun q r => by simp only [mask, mem_singleton, eq_comm]) nn (fun q => (hw q).2)
      (fun q => sensitive.change nn q z)
  have pos := W.budget_nn
  have bound := RouteCount.resampling_bound D W.schedule f w nn cap L
    (by positivity : 0 ≤ 12 * W.budgetConstant + 2) hb ha.1 cost root est k
  simpa only [len, historyPrice, Nat.add_assoc, show (2 + 1 : ℕ) = 3 by decide] using bound


theorem ordinary_cost (hB : W.process.recipe.calibrated B) {a : P → ℝ} {j : Fin R}
    {limit risk : ℝ} (data : W.CostBound B a j limit risk) :
    B.source.law.prob (fun x => limit < W.process.tests.cost B a j x) ≤ risk := by
  let μ := B.source.law
  have roots : ∑ q, data.w q * B.source.pairRate W.schedule q ≤ data.roots := by
    refine le_trans ?_ data.sum
    rw [mul_sum]
    refine sum_le_sum fun q _ => ?_
    have h := W.pair_charge hB {q}
    rw [sum_singleton, sum_singleton] at h
    exact (mul_le_mul_of_nonneg_left h (data.bound q).1).trans_eq (mul_left_comm _ _ _)
  have pos : 0 ≤ W.impactBound (2 * j.val) := by
    have := W.budget_nn
    unfold impactBound
    positivity
  have bound : μ.avg data.f + data.margin ≤ data.threshold :=
    (add_le_add_left (le_add_of_nonneg_right (mul_nonneg data.unit.1 pos)) data.margin).trans
      data.mean
  have tail := μ.upper_moment data.f 2 data.positive
    ((W.ordinary_history hB j.val data.f data.w data.unit data.bound roots
      data.sensitive 2).trans data.fourth)
  exact (μ.prob_mono (fun x hx =>
    bound.trans (le_of_not_ge (fun h => (not_lt_of_ge (data.controls x h)) hx)))).trans tail

end
end TotalColoring.Selection.VacancyData
