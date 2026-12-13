import TotalColoring.CountBudget
import TotalColoring.CountInfluence
import TotalColoring.ResamplingBound

/-! Even moments of the fraction of vertices covered by retained paths
in a test set. Only the two mask sums and numerical parameters remain. -/

namespace TotalColoring.Selection.VacancyData

open Finset RouteCount
noncomputable section

variable {P V C : Type} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
    [Fintype C] {R : ℕ} (W : VacancyData P V C R) {B : BitTable P R}
    (K : P → Run P R → Prop) (Y : Finset V) (mask : P → Finset P)

def momentPrice (d : ℝ) (k : ℕ) :=
  let m := k * (4 * R + 3)
  Source.budget (fun _ => 1) k * (2 / W.degree *
    ((4 * W.budgetConstant + m) * (d + m) ^ (4 * R + 2))) ^ k

theorem score_moment (hB : W.process.recipe.calibrated B) (sub : W.Retained K)
    (real : Y ⊆ W.real) (size : (Y.card : ℝ) ≤ W.degree)
    (rule : W.FinalRule K mask) (sym : ∀ q p, p ∈ mask q ↔ q ∈ mask p)
    {d : ℝ} (hd : 12 * W.budgetConstant ≤ d)
    (budget : ∀ x, ∑ p ∈ mask x, B.source.pairRate W.schedule p ≤ d)
    (k : ℕ) :
    B.source.law.avg (fun x =>
      |W.score K Y x - B.source.law.avg (W.score K Y)| ^ (2 * k)) ≤ W.momentPrice d k := by
  let row : Row P := fun q => insert q (W.schedule.adj q)
  let L := mask :: (List.replicate (2 * R) row ++ List.replicate (2 * R) row ++ [mask])
  have len : L.length = 4 * R + 2 := by simp only [L, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil]; omega
  have cost : ∀ N ∈ L, ∀ x, ∑ p ∈ N x, B.source.pairRate W.schedule p ≤ d := by
    intro N mem x
    simp only [L, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at mem
    rcases mem with h | ((⟨_, h⟩ | ⟨_, h⟩) | h)
    · exact h.symm ▸ budget x
    · subst N
      exact (W.closed_budget hB x).trans hd
    · subst N
      exact (W.closed_budget hB x).trans hd
    · subst N
      exact budget x
  have pos := W.positive
  have large := W.degree_ge
  have nn := W.budget_nn
  have weights (p : P) := W.scoreWeight_bounds Y p
  have roots : ∑ p, W.scoreWeight Y p * B.source.pairRate W.schedule p ≤
      4 * W.budgetConstant := by
    refine le_trans ?_ (W.scoreWeight_doubled hB Y size)
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (B.source.pair_bounds W.schedule p).2 (weights p).1
  have cap (p : P) : W.scoreWeight Y p ≤ 1 :=
    (weights p).2.trans ((div_le_iff₀ pos).mpr (by linarith only [large]))
  have est (z : Copies P (PathRecord R)) :
      ∑ p, Source.change (W.score K Y) p z ^ 2 ≤
        2 / W.degree * starts (W.schedule.either z) L (W.scoreWeight Y) :=
    influence_sq W.schedule.adj mask mask (W.schedule.either z) (2 * R)
      (W.scoreWeight Y) (fun p => Source.change (W.score K Y) p z) W.schedule.symm
      sym (fun p => (weights p).1) (fun p => (weights p).2)
      (fun p => W.score_change K Y mask sub real rule p z)
  have bound := resampling_bound B.source W.schedule (W.score K Y) (W.scoreWeight Y)
    (fun p => (weights p).1) cap L ((by positivity : 0 ≤ 12 * W.budgetConstant).trans hd)
    (by positivity : 0 ≤ 4 * W.budgetConstant) (by positivity : 0 ≤ 2 / W.degree)
    cost roots est k
  simpa only [len, momentPrice, Nat.add_assoc, show (2 + 1 : ℕ) = 3 by decide] using bound

end
end TotalColoring.Selection.VacancyData
