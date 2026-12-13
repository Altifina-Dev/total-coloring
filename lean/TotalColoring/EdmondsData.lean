import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Edges have persistent names across contractions. Edges contracted
to a loop will be given weight zero. -/

namespace TotalColoring.Edmonds

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def cross (l r : E → V) (S : Finset V) : Finset E :=
  univ.filter fun e => ¬ (l e ∈ S ↔ r e ∈ S)

def wt (w : E → ℝ) (A : Finset E) : ℝ := ∑ e ∈ A, w e

structure Feasible (l r : E → V) (w : E → ℝ) : Prop where
  nn : ∀ e, 0 ≤ w e
  loop : ∀ e, l e = r e → w e = 0
  unit : ∀ v, wt w (cross l r {v}) = 1
  cut : ∀ S : Finset V, Odd S.card → 1 ≤ wt w (cross l r S)

def Perfect (l r : E → V) (w : E → ℝ) (M : Finset E) : Prop :=
  (∀ e ∈ M, 0 < w e) ∧ ∀ v, (M ∩ cross l r {v}).card = 1

def Marginals (w : E → ℝ) (p : Finset E → ℝ) : Prop :=
  (∀ M, 0 ≤ p M) ∧ (∑ M, p M) = 1 ∧
  ∀ e, (∑ M : Finset E, if e ∈ M then p M else 0) = w e

def Decomposes (l r : E → V) (w : E → ℝ) : Prop :=
  ∃ p, Marginals w p ∧ ∀ M, 0 < p M → Perfect l r w M

omit [Fintype V] [DecidableEq E] in
@[simp] theorem mem_cross {l r : E → V} {S : Finset V} {e : E} :
    e ∈ cross l r S ↔ ¬ (l e ∈ S ↔ r e ∈ S) := by
  simp [cross]

end
end TotalColoring.Edmonds
