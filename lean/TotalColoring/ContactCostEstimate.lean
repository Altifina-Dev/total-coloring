import TotalColoring.ContactRate
import TotalColoring.ContactMatrix

/-! Expand the cost over real ends, then group the paths at each
end by their opposite end. The row on the right includes every
partner, whether or not its path can be attempted. -/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}
    (j : Fin R) (c : C)

def realCharge (u : Z → ℝ) (p : P) :=
  if W.graph.colour p = c then ∑ x ∈ W.graph.ends p ∩ W.real, u x else 0

theorem cost_rows (B : BitTable P R) (u : Z → ℝ) (z : Run P R) :
    W.process.tests.cost B (W.realCharge c u) j z =
      ∑ x ∈ W.real, ∑ p ∈ W.graph.row x c,
        B.rate p j * (if W.process.tests.eligible j z p then u x else 0) := by
  have row (x : Z) : W.graph.row x c =
      univ.filter (fun p => x ∈ W.graph.ends p ∧ W.graph.colour p = c) := by
    ext p
    simp [Incidence.row, Incidence.family, Incidence.incident]
  simp_rw [row, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have sub : W.graph.ends p ∩ W.real = W.real.filter (fun x => x ∈ W.graph.ends p) := by
    ext x
    simp [and_comm]
  by_cases col : W.graph.colour p = c
  · by_cases av : W.process.tests.eligible j z p
    · simp [realCharge, av, col, sub, sum_filter, mul_sum]
    · simp [av]
  · simp [realCharge, col]

variable [Fintype Z]

theorem cost_estimate (hB : W.process.recipe.calibrated B) (u : Z → ℝ)
    (hu : ∀ x, 0 ≤ u x) (z : Run P R) :
    W.process.tests.cost B (W.realCharge c u) j z ≤
      8 * W.sigma j * W.estimate B j c (W.matrix c) u z / W.stage j := by
  rw [W.cost_rows, estimate]
  simp only [sum_div_const, mul_sum]
  apply sum_le_sum
  intro x hx
  rw [← W.graph.sum_entries W.a W.b _ x c]
  apply sum_le_sum
  intro y _
  unfold matrix
  simp only [mul_sum, sum_mul, sum_div_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hr, rfl⟩ := mem_filter.mp hp
  exact W.rate_factor j c hB z x hx p hr (u x) (hu x)

end
end TotalColoring.Selection.VacancyData
