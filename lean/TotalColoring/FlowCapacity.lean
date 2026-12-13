import TotalColoring.FlowShift
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The finite bipartite flow criterion with unit row demands.
If a minimizing allocation overloads a column, the overloaded columns
and the rows reaching them exhibit a deficient cut. -/

namespace TotalColoring.Flow

open Finset
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

open scoped Classical

variable {c f : X → Y → ℝ} {u : ℝ}

def Cuts (c : X → Y → ℝ) (u : ℝ) : Prop :=
  ∀ (S : Finset X) (Z : Finset Y),
    (S.card : ℝ) ≤ (∑ x ∈ S, ∑ y ∈ Zᶜ, c x y) + Z.card * u

theorem solve (pos : ∀ x y, 0 ≤ c x y) (cuts : Cuts c u) :
    ∃ f ∈ rows c, ∀ y, load f y ≤ u := by
  obtain ⟨f,hf,opt⟩ := minimizing pos (fun x => by simpa using cuts {x} ∅)
  refine ⟨f,hf,?_⟩
  intro y
  by_contra! over
  let Z := univ.filter (fun j => u < load f j)
  let S := univ.filter (fun i => ∃ j ∈ Z, 0 < f i j)
  have excess : (Z.card : ℝ) * u < ∑ j ∈ Z, load f j := by
    have ne : Z.Nonempty := ⟨y, mem_filter.mpr ⟨mem_univ _,over⟩⟩
    simpa using sum_lt_sum_of_nonempty ne (fun j hj => show u < load f j from (mem_filter.mp hj).2)
  have used (j : Y) (hj : j ∈ Z) : load f j = ∑ i ∈ S, f i j := by
    refine (sum_subset (subset_univ S) ?_).symm
    intro i _ hi
    exact le_antisymm (le_of_not_gt fun h => hi (mem_filter.mpr
      ⟨mem_univ _,j,hj,h⟩)) (hf.1.1 i j)
  have sat (i : X) (hi : i ∈ S) (k : Y) (hk : k ∈ Zᶜ) : c i k = f i k := by
    obtain ⟨j,hj,h⟩ := (mem_filter.mp hi).2
    have le : load f k ≤ u := le_of_not_gt fun lt =>
      mem_compl.mp hk (mem_filter.mpr ⟨mem_univ _,lt⟩)
    exact (full hf opt h (le.trans_lt (mem_filter.mp hj).2)).symm
  have total : (∑ i ∈ S, ∑ k ∈ Zᶜ, c i k) + (∑ j ∈ Z, load f j) = (S.card : ℝ) := by
    rw [sum_congr rfl used, sum_comm (s := Z), ← sum_add_distrib]
    calc
      _ = ∑ _i ∈ S, (1:ℝ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_congr rfl (sat i hi), add_comm, sum_add_sum_compl, hf.2 i]
      _ = _ := by simp
  linarith only [cuts S Z, excess, total]

end
end TotalColoring.Flow
