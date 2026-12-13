import TotalColoring.StagesData

/-! No restoration follows the last stage, including when that
stage has smaller width than all earlier stages. -/

namespace TotalColoring.Stages

open Finset Split Round Restore
open scoped Classical

variable {V K : Type} [Fintype V] [DecidableEq V]
    {d N t r j : ℕ} {L γ : ℝ} {J : Fin r → SimpleGraph V}
    {G F : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset (Finset V)} {Y Z U : K → Finset V} {X : V → Finset V}

theorem terminal (pick : Picked G A d N j t r L J) (gp : 0 < γ) :
    Output G F A Y Z U X J (fun _ => 0) d N 1 γ := by
  refine ⟨fun i => (pick.1 i).2, pick.2.1, fun i _ _ h => .inl ((pick.1 i).1 h),
    ?_, fun _ => Nat.zero_le _, ?_, ?_, ?_⟩
  · intro x
    have inc : (selected J).neighborFinset x ⊆ G.neighborFinset x := by
      intro y hy
      exact (G.mem_neighborFinset x y).mpr (pick.subgraph (((selected J).mem_neighborFinset x y).mp hy))
    rw [added, excess, sdiff_eq_empty_iff_subset.mpr inc, card_empty, Nat.cast_zero]
    unfold err
    positivity
  · intro S hs
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, one_mul]
    exact pick.requests_near hs
  · intro S _
    simp only [Nat.cast_zero, sum_const_zero]
    unfold grant err
    positivity
  · intro k
    simp only [Nat.cast_zero, sum_const_zero]
    unfold slope toll err
    positivity

end TotalColoring.Stages
