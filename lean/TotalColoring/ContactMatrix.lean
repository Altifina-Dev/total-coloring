import TotalColoring.ContactEstimate
import TotalColoring.SelectionMenuEntries

/-! The retained endpoint weights form a symmetric matrix with row and
column sums at most one. Only real pairs require an entry bound. -/

namespace TotalColoring.Selection

open Finset
noncomputable section

variable {P Z C : Type*} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ}

namespace VacancyData

variable (W : VacancyData P Z C R)

def matrix (c : C) (x y : Z) :=
  ∑ p ∈ (W.graph.row x c).filter (fun p => oppositeEnd W.a W.b x p = y), W.weight p

theorem matrix_nn (c : C) (x y : Z) : 0 ≤ W.matrix c x y :=
  sum_nonneg fun p _ => (W.weights p).1

private theorem reverse_entry (c : C) (x y : Z) :
    (W.graph.row x c).filter (fun p => oppositeEnd W.a W.b x p = y) ⊆
      (W.graph.row y c).filter (fun p => oppositeEnd W.a W.b y p = x) := by
  intro p hp
  obtain ⟨hr, rfl⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
    (mem_inter.mp hr).2⟩, ?_⟩
  · rw [W.ends, oppositeEnd]
    split <;> simp
  · have hx : x ∈ W.graph.ends p := (mem_filter.mp (mem_inter.mp hr).1).2
    rw [W.ends, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> by_cases h : W.a p = W.b p <;> simp [oppositeEnd, h]

theorem matrix_symm (c : C) (x y : Z) : W.matrix c x y = W.matrix c y x :=
  sum_congr (Subset.antisymm (W.reverse_entry c x y) (W.reverse_entry c y x)) (fun _ _ => rfl)

variable [Fintype Z]

theorem matrix_rows (c : C) (x : Z) : ∑ y, W.matrix c x y ≤ 1 :=
  (W.graph.sum_entries W.a W.b W.weight x c).trans_le (W.rows x c)

theorem matrix_cols (c : C) (y : Z) : ∑ x, W.matrix c x y ≤ 1 := by
  simp_rw [W.matrix_symm c _ y]
  exact W.matrix_rows c y

end VacancyData

theorem MenuData.matrix_entry (M : MenuData P Z C) (T : M.Parameters R) (c : C)
    (x : Z) (hx : x ∈ M.real) (y : Z) (hy : y ∈ M.real) :
    (M.toVacancyData T).matrix c x y ≤ M.tau₁ / M.degree := by
  refine le_trans ?_ (M.entry x hx y hy c)
  exact sum_le_sum fun p _ => (M.weight_bound p).2

end
end TotalColoring.Selection
