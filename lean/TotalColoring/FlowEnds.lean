import TotalColoring.FlowLong
import TotalColoring.FlowTests

/-! Live endpoints and the charge of a single color. Only
ordinary outcomes can contribute to these tests. -/

namespace TotalColoring.Flow

open StoppedWalk Finset Selection
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] {S : C → Finset V} {n : ℕ}
    (live : Finset V) (x : Index S → Pick V n)

def ends (c : C) : Finset V :=
  live.filter fun y => ∃ i, i.1 = c ∧ (x i).1 = y ∧ (x i).2.isSome

omit [Fintype V] in
theorem ends_sub (c : C) : ends live x c ⊆ live := filter_subset _ _

omit [Fintype V] in
theorem ends_cover (c : C) (y : V) (hy : y ∈ ends live x c) :
    ∃ i, i.1 = c ∧ (x i).1 = y ∧ (x i).2.isSome := (mem_filter.mp hy).2

def single (c : C) (f : V → ℝ) (k : C) (y : V) :=
  if k = c ∧ y ∈ live then f y else 0

omit [Fintype V] [Fintype C] in
theorem single_nn (c : C) {f : V → ℝ} (pos : ∀ y, 0 ≤ f y) (k : C) (y : V) :
    0 ≤ single live c f k y := by unfold single; split; exact pos y; exact le_rfl

theorem single_sum (c : C) (f : V → ℝ) :
    ∑ k, ∑ y, single live c f k y = ∑ y ∈ live, f y := by
  rw [sum_comm]
  simp [single, ite_and, sum_ite_mem]

omit [Fintype V] in
theorem end_sum (c : C) (f : V → ℝ) (pos : ∀ y, 0 ≤ f y) :
    ∑ y ∈ ends live x c, f y ≤ ∑ i, endpoint (single live c f) i (x i) := by
  let g (i : Index S) := endpoint (single live c f) i (x i)
  have nn (i) : 0 ≤ g i := by
    unfold g endpoint
    split
    · exact single_nn live c pos _ _
    exact le_rfl
  calc
    _ ≤ ∑ y ∈ ends live x c, ∑ i, if y = (x i).1 then g i else 0 := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨i,hi,eq,long⟩ := ends_cover live x c y hy
      refine le_trans ?_ (single_le_sum (f := fun j => if y = (x j).1 then g j else 0)
        (fun j _ => by split; exact nn j; exact le_rfl) (mem_univ i))
      simp [g,endpoint,single,hi,eq,long,ends_sub live x c hy]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_ite_eq']
      split
      · exact le_rfl
      exact nn i

end
end TotalColoring.Flow
