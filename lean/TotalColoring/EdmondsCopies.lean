import TotalColoring.EdmondsData
import Mathlib.Algebra.Order.Field.Basic

/-! Two copies of the graph and an edge at each vertex between copies.
The edge names distinguish a copy of an original edge from a link. -/

namespace TotalColoring.Edmonds

open Finset
open scoped Classical
noncomputable section

variable {V E : Type}

def first (l : E → V) : (Bool × E) ⊕ V → Bool × V
  | .inl (i, e) => (i, l e)
  | .inr v => (false, v)

def last (r : E → V) : (Bool × E) ⊕ V → Bool × V
  | .inl (i, e) => (i, r e)
  | .inr v => (true, v)

def cost (a b : ℝ) : (Bool × E) ⊕ V → ℝ
  | .inl _ => a
  | .inr _ => b

end
end TotalColoring.Edmonds
