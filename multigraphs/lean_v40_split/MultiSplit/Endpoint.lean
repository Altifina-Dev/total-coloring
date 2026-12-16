import MultiSplit.Plan

/-! The two endpoint choices for Lemma 14.2 have zero discrepancy
on every test and on all induced subgraphs. -/

namespace MultiTotal.Division.Plan

open Finset Factor TotalColoring.Split

variable {V E J : Type} [Fintype V] [DecidableEq E] {G : Graph V E} {p : ℕ}
    (P : Plan G J p) {A : Finset E} {k : ℕ} {z : ℝ}

theorem full (N : ℕ) (kp : 0 < k) (zp : 0 < z) (ready : P.Ready A k z) :
    P.Good A A k k N z := by
  have ratio : (k : ℝ) / k = 1 := div_self (by positivity)
  have exactBound (t : ℝ) : |t - (k : ℝ) / k * t| ≤ a₁ p z := by
    rw [ratio, one_mul, sub_self, abs_zero]
    unfold a₁ a₀
    positivity
  refine ⟨Subset.refl _, ready.regular, fun _ _ _ => exactBound _, fun _ _ => exactBound _,
    fun _ => exactBound _, fun _ => exactBound _, fun _ => exactBound _, fun S _ _ => ?_⟩
  rw [ratio, one_mul, sub_self, abs_zero]
  unfold err
  positivity

theorem empty (N : ℕ) (zp : 0 < z) : P.Good A ∅ k 0 N z := by
  have bound : 0 ≤ a₁ p z := by unfold a₁ a₀; positivity
  refine ⟨empty_subset _, fun _ _ => by simp [Graph.star], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ j
    simpa [cl, Graph.star] using bound
  · intro x _
    simpa [bag, saved, row] using bound
  · intro x
    simpa [Graph.star] using bound
  · intro i
    simpa [signed, Graph.star] using bound
  · intro t
    simpa [count] using bound
  · intro S _ _
    have pos : 0 ≤ 3 * err k * S.card := by unfold err; positivity
    simpa [mass] using pos

end MultiTotal.Division.Plan
