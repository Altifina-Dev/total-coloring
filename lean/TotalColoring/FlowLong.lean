import TotalColoring.FlowLevels
import TotalColoring.FlowMenu

/-! Any nonnegative test of the ordinary endpoints has expectation
at most the endpoint capacity times the sum of its coefficients. -/

namespace TotalColoring.Flow

open StoppedWalk Finset Selection
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] {S : C → Finset V} {n : ℕ}

def endpoint (f : C → V → ℝ) (i : Index S) (a : Pick V n) :=
  if a.2.isSome then f i.1 a.1 else 0

namespace Table

variable (U : Table S n) {u : ℝ}

def EndCap (u : ℝ) : Prop := ∀ c y, ∑ x ∈ S c, ∑ r, U.long c x y r ≤ u

theorem mean_endpoint (cap : U.EndCap u) (f : C → V → ℝ) (pos : ∀ c v, 0 ≤ f c v) :
    mean U.law (endpoint f) ≤ (∑ c, ∑ y, f c y) * u := by
  let g (c : C) (_ : V) (a : Pick V n) : ℝ := if a.2.isSome then f c a.1 else 0
  refine (U.total_sum g).trans_le ?_
  simp only [g, Option.isSome_none, Bool.false_eq_true, ite_false, zero_mul,
    sum_const_zero, zero_add, Option.isSome_some, ite_true, ← mul_sum]
  rw [sum_mul]
  refine sum_le_sum fun c _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (cap c y) (pos c y)

end Table
end
end TotalColoring.Flow
