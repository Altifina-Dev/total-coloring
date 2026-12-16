import MultiShortcut.Light
import MultiWalk.Scale
import TotalColoring.ReturnLoss

/-! Proposition 14.7, return bound on the live vertices. The same
time is used for all nonexceptional starting vertices. -/

namespace MultiTotal.Shortcut

open Walk Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

theorem diagonal {Q : Matrix V V ℝ} (h : Kernel Q) (W : Finset V)
    (A B : I → Finset V) (ab : ∀ i, Disjoint (A i) (B i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (ordinary : ∀ i, B i = ∅ → ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y →
      0.99 ≤ ((A i).card:ℝ) * Q x y)
    (size : ∀ i, (B i).Nonempty → 0.9 * max ((A i).card : ℝ) (B i).card ≤ min ((A i).card : ℝ) (B i).card)
    (lower : ∀ i x, x ∈ A i → ∀ y, y ∈ B i →
      0.99 ≤ max ((A i).card : ℝ) (B i).card * Q x y)
    (cover : ∀ y, y ∈ W ∨ ∃ i, y ∈ A i ∪ B i)
    {D N β k ε γ l t a : ℝ} (ap : 0 < a) (dp : 0 < D) (bp : 0 < β) (gp : 0 < γ)
    (lp : 0 < l) (tp : 0 < t) (en : 0 ≤ ε) (tiny : 2.5 * β ≤ k)
    (enough : 4 / t ≤ N)
    (budget : t + 2 * (100 / γ) ^ 2 * k + 200 * (N/a) * ε / γ ≤ 1 / l)
    (large : ∀ i, 8 * a * D ≤ (A i ∪ B i).card)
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
  have base : t + 2 * (100 / γ) ^ 2 * k + 600 * (N/(3*a)) * ε / γ ≤ 1 / l := by
    refine le_trans ?_ budget
    exact le_of_eq (by field_simp; ring)
  have pay := return_value dp gp lp base
  rw [show 6 * (N/(3*a)) = 2 * (N/a) by field_simp; ring] at pay
  refine le_trans ?_ pay
  exact h.return_bound x W (by positivity) (by positivity) (by positivity)
    width cap steps timing loss cuts
    (Shortcut.light h W A B ab dis ordinary size lower cover dp ap en tiny large cap x plain)

end
end MultiTotal.Shortcut
