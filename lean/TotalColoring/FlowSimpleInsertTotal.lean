import TotalColoring.FlowSimpleInsert

/-! Section 7. Sum the first-jump charges using the number of
colors in which each endpoint is a start. Only the charge for
later jumps has to be summed over all colors. -/

namespace TotalColoring.StoppedWalk

open Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    {M R K : C → Matrix V V ℝ} {S : Finset V} {σ t δ b p a : ℝ} {n : ℕ}
    {good : C → V → Prop}

theorem pair_insert_total (h : ∀ c, JumpData S (M c) (R c) (K c) (good c) σ t δ b p)
    (cap : ∀ c x y, (R c + K c) x y ≤ p) (pn : 0 ≤ p) (T : C → Finset V)
    (miss : ∀ c, ∀ x ∈ T c, ¬good c x) (μ : C → V → V → PairRoute V n → ℝ)
    (dom : ∀ c x y r, μ c x y r ≤ 2 * pairWeight (R c + K c) (M c) n x y r)
    (few : ∀ x, ((univ.filter fun c => x ∈ T c).card : ℝ) ≤ a) (u v : V) :
    (∑ c, ∑ x ∈ T c, ∑ y, ∑ r : PairRoute V n,
      if pairInserts u v x r then μ c x y r else 0) ≤
      4 * p * a + (Fintype.card C : ℝ) * (4 * n * (b * p) * p) := by
  have side (x : V) : (∑ c, if x ∈ T c then 2 * p else 0) ≤ a * (2 * p) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (few x) (by positivity)
  refine (sum_le_sum fun c _ => (h c).pair_insert (cap c) (T c) (miss c) (μ c)
    (dom c) u v).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ]
  linarith only [side u, side v]

end TotalColoring.StoppedWalk
