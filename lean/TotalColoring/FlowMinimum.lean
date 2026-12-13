import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A capacitated allocation by convex minimization.
Among all admissible rows, minimize the sum of squared column loads. -/

namespace TotalColoring.Flow

open Finset
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def load (f : X → Y → ℝ) (y : Y) := ∑ x, f x y

def cost (f : X → Y → ℝ) := ∑ y, (load f y)^2

def rows (c : X → Y → ℝ) : Set (X → Y → ℝ) :=
  Set.Icc 0 c ∩ {f | ∀ x, ∑ y, f x y = 1}

theorem minimizing {c : X → Y → ℝ} (pos : ∀ x y, 0 ≤ c x y)
    (wide : ∀ x, 1 ≤ ∑ y, c x y) :
    ∃ f ∈ rows c, ∀ g ∈ rows c, cost f ≤ cost g := by
  have closed : IsClosed {f : X → Y → ℝ | ∀ x, ∑ y, f x y = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (continuous_finsetSum _ fun y _ => (continuous_apply y).comp (continuous_apply x))
      continuous_const
  have compact : IsCompact (rows c) := isCompact_Icc.inter_right closed
  have cont : Continuous (cost (X := X) (Y := Y)) := by
    unfold cost load
    exact continuous_finsetSum _ fun y _ => (continuous_finsetSum _ fun x _ =>
      (continuous_apply y).comp (continuous_apply x)).pow 2
  refine compact.exists_isMinOn ?_ cont.continuousOn
  refine ⟨fun x y => c x y / ∑ z, c x z, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    exact div_nonneg (pos x y) (zero_le_one.trans (wide x))
  · intro x y
    exact div_le_self (pos x y) (wide x)
  · intro x
    dsimp
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (zero_lt_one.trans_le (wide x)).ne'

end
end TotalColoring.Flow
