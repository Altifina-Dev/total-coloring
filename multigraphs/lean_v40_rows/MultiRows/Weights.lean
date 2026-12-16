import MultiRows.Mix
import MultiRows.Geometry

/-! Every nonempty shore is one of the later parts. The right
shore of an ordinary core contributes zero weight. -/

namespace MultiTotal.Rows

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N : ℕ} {η ξ b : ℝ} {C : Grouping P J}

omit [Fintype V] [DecidableEq V] in
theorem Shape.weights (h : Shape C G μ N d η ξ) (bn : 0 ≤ b) (le : η ≤ b)
    (i : Core C) :
    Grouping.weight (P := P) G (lhs C i) ≤ b*d^2 ∧
    Grouping.weight (P := P) G (rhs C i) ≤ b*d^2 := by
  have cap (u : I) (hu : u ∉ (mixed C).K) :
      Grouping.weight (P := P) G (P.part u) ≤ b*d^2 := by
    have mem : u ∉ C.K ∨ P.opposite u ≠ u :=
      or_iff_not_imp_left.mpr fun hn eq => hu (mem_filter.mpr ⟨not_not.mp hn,eq⟩)
    exact (h u mem).2.2.1.trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))
  rw [lhs_eq,rhs_eq,Grouping.R]
  refine ⟨cap _ ((mixed C).free i),?_⟩
  split
  · rw [Grouping.weight,sum_empty]
    positivity
  apply cap
  intro hi
  have back := (mixed C).opp _ hi
  rw [P.inv] at back
  exact (mixed C).free i back

end
end MultiTotal.Rows
