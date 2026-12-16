import MultiPhysical.Layout
import MultiMain.ActualInput
import MultiGroup.Names

/-! The estimates for the original names distinguish grouped
parts, whose cap comes from the representatives, from ordinary
and paired parts with padding, whose totals use the density. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host Physical MultiTotal.Group
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype E] {r d : ℕ}

structure Counts (C : Grouping P J) (G : Graph V E) (M : Fin r → Finset E)
    (d : ℕ) (b : ℝ) : Prop where
  grouped : ∀ i ∉ C.K, ∀ c, (incidences G (M c) (P.part i):ℝ) ≤
    3*(d:ℝ)^((7:ℝ)/8) + b*d
  ordinary : ∀ i ∈ C.K, P.opposite i = i → ∀ c,
    (incidences G (M c) (P.part i):ℝ) ≤
      3*(d:ℝ)^((7:ℝ)/8) + Stage.density G P d i*d
  paired : ∀ i ∈ C.K, P.opposite i ≠ i → ∀ c,
    (incidences G (M c) (P.part i):ℝ) ≤
      3*(d:ℝ)^((7:ℝ)/8) + (2 + Stage.density G P d i*(d:ℝ)^2/r)
  total : ∀ i ∈ C.K,
    |(∑ c, (incidences G (M c) (P.part i):ℝ)) - r*Stage.density G P d i*d| ≤
      (d:ℝ)^((19:ℝ)/10)

theorem grouped_index (C : Grouping P J) (i : I) (hi : i ∉ C.K) :
    ∃ j w, part C (.inl (j,w)) = P.part i := by
  obtain ⟨j,hj⟩ := C.cover i hi
  rcases hj with rfl | rfl
  · exact ⟨j,true,rfl⟩
  by_cases fixed : P.opposite (C.head j) = C.head j
  · rw [fixed]
    exact ⟨j,true,rfl⟩
  exact ⟨j,false,ite_eq_right fixed⟩

theorem weight_density (C : Grouping P J) (G : Graph V E) (d : ℕ) (i : C.K) :
    Inputs.weight C G d i = Stage.density G P d i.val := by
  unfold Inputs.weight Stage.density
  rw [show G.partLoad C.pads i = G.partLoad P i.val from
    G.partLoad_subParts P C.K C.opp i]

end
end MultiTotal.Placement
