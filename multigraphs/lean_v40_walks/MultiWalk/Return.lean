import MultiWalk.Light
import MultiWalk.Scale
import TotalColoring.ReturnLoss

/-! Lemma 9.3 from the cut estimate on the live vertices. The same
time is used for all nonexceptional starting vertices. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

theorem paper_return {Q : Matrix V V ℝ} (h : Kernel Q) (W : Finset V)
    (A B : I → Finset V) (ab : ∀ i, Disjoint (A i) (B i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (size : ∀ i, 0.99 * max ((A i).card : ℝ) (B i).card ≤ min ((A i).card : ℝ) (B i).card)
    (lower : ∀ i x, x ∈ A i → ∀ y, y ∈ B i →
      0.99 ≤ max ((A i).card : ℝ) (B i).card * Q x y)
    (cover : ∀ y, y ∈ W ∨ ∃ i, y ∈ A i ∪ B i)
    {D N β k ε γ l t : ℝ} (dp : 0 < D) (bp : 0 < β) (gp : 0 < γ)
    (lp : 0 < l) (tp : 0 < t) (en : 0 ≤ ε) (tiny : 2.5 * β ≤ k)
    (enough : 4 / t ≤ N)
    (budget : t + 2 * (100 / γ) ^ 2 * k + 600 * N * ε / γ ≤ 1 / l)
    (large : ∀ i, 0.49 * D ≤ (A i ∪ B i).card)
    (cap : ∀ i j, Q i j ≤ 100 / (γ * D))
    (cuts : ∀ U : Finset V, (U.card : ℝ) ≤ N * D → k * D ≤ ((U ∩ W).card : ℝ) →
      β * D ≤ cut Q U)
    (x : V) (plain : ∀ i, ∑ y ∈ A i ∪ B i, Q x y ≤ ε) :
    (Q ^ (2 * duration γ ((t * β)^2 / (16 * N)))) x x ≤ 1 / (l * D) := by
  have np := lt_of_lt_of_le (by positivity : 0 < 4 / t) enough
  obtain ⟨steps, e, timing, loss⟩ := return_scale np dp tp bp gp
  have width : 4 ≤ t / D * (N * D) := by
    rw [show t / D * (N * D) = N * t by field_simp]
    exact (div_le_iff₀ tp).mp enough
  refine le_trans ?_ (return_value dp gp lp budget)
  exact h.return_bound x W (by positivity) (by positivity) (by positivity)
    width cap steps timing loss cuts
    (light h W A B ab dis size lower cover dp en tiny large cap x plain)

end
end MultiTotal.Walk
