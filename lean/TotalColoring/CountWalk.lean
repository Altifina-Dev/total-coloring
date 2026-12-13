import TotalColoring.SelectionCovarianceOpen

/-! Count live routes by successively exposing coordinates. Each row
describes the possible next steps. Different rows may use different
relations. -/

namespace TotalColoring.Selection.RouteCount

open Finset
open scoped Classical
noncomputable section

abbrev Row (P : Type) := P → Finset P

variable {P A : Type}

/-- The root is fixed. Each later position must be live. -/
def walk (live : P → Prop) : List (Row P) → P → ℝ
  | [], _ => 1
  | N :: L, x => ∑ y ∈ N x, if live y then walk live L y else 0

def starts [Fintype P] (live : P → Prop) (L : List (Row P)) (w : P → ℝ) :=
  ∑ x, if live x then w x * walk live L x else 0

theorem walk_nn (live : P → Prop) (L : List (Row P)) (x : P) : 0 ≤ walk live L x := by
  induction L generalizing x with
  | nil => simp [walk]
  | cons N L ih =>
    rw [walk]
    exact sum_nonneg fun y _ => by split <;> first | exact ih y | exact le_rfl

theorem starts_nn [Fintype P] (live : P → Prop) (L : List (Row P)) (w : P → ℝ)
    (hw : ∀ x, 0 ≤ w x) : 0 ≤ starts live L w := by
  exact sum_nonneg fun x _ => by split <;> first | exact mul_nonneg (hw x) (walk_nn live L x) | exact le_rfl

end
end TotalColoring.Selection.RouteCount
