import TotalColoring.RestoreMatch
import TotalColoring.RestoreBoundary

/-! Fixed tests for each copy. D is the original graph. The row
X x lists the boundary neighbors and the connector neighbors of x,
and U k contains all nonempty rows in the kth block. -/

namespace TotalColoring.Restore

open Finset Split Round SimpleGraph
open scoped Classical
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] {d p N : ℕ} {γ : ℝ}

structure Layout (D : SimpleGraph V) [DecidableRel D.Adj] (A : Finset (Finset V))
    (Y Z U : K → Finset V) (X : V → Finset V) (d p N : ℕ) (γ : ℝ) : Prop where
  low : ∀ x, D.degree x ≤ d
  orig : ∀ x, D.neighborFinset x ∈ A
  fam : Family A d p N
  sides : Sides Y Z
  left : ∀ k, Y k ∈ A
  right : ∀ k, Z k ∈ A
  large : ∀ k, 8 * (d : ℝ)^2 < (Z k).card * (γ * d / 3)
  pure : ∀ k, ∀ z ∈ Z k, D.neighborFinset z ⊆ Y k
  sep : Pairwise fun i j => Disjoint (U i) (U j)
  size : ∀ k, (U k).card ≤ 1001 * N
  sub : ∀ x, X x ⊆ D.neighborFinset x
  rows : ∀ k, ∀ x ∈ U k, X x ∈ A ∨ X x = ∅
  levels : ∀ k, ∀ j < d, level (U k) X j ∈ A ∨ level (U k) X j = ∅
  cover : ∀ k, ∀ x ∈ Y k ∪ Z k, ∀ y, D.Adj x y → ¬ across (Y k) (Z k) (x,y) →
    x ∈ U k ∧ y ∈ X x

variable {D : SimpleGraph V} [DecidableRel D.Adj] {A : Finset (Finset V)}
    {Y Z U : K → Finset V} {X : V → Finset V}

omit [Fintype K] in
theorem Layout.row_bound (h : Layout D A Y Z U X d p N γ) (x : V) : (X x).card ≤ d := by
  apply (card_le_card (h.sub x)).trans
  rw [card_neighborFinset_eq_degree]
  exact h.low x

theorem Layout.tests (h : Layout D A Y Z U X d p N γ)
    (dn : d ≤ N) (cap : 1001 * N ≤ d ^ 2) (two : 2 ≤ d) (three : 3 ≤ p) :
    Rows A (boundary U X) d p N := by
  refine boundary_rows U X h.sep h.size h.row_bound ?_ h.rows h.levels dn cap two three
  intro x
  have sub : (univ.filter fun y => x ∈ X y) ⊆ D.neighborFinset x := by
    intro y hy
    exact (D.mem_neighborFinset x y).mpr ((D.mem_neighborFinset y x).mp
      (h.sub y (mem_filter.mp hy).2)).symm
  apply (card_le_card sub).trans
  rw [card_neighborFinset_eq_degree]
  exact h.low x

end
end TotalColoring.Restore
