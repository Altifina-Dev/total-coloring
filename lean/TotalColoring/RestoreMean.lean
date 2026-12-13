import TotalColoring.RestoreData

/-! A test specifies ordered pairs of a choosing vertex and a
neighbor. Disjoint buckets mean that each ordered pair can contribute
from at most one coordinate. -/

namespace TotalColoring.Restore

open Finset
open scoped Classical
noncomputable section

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P]
    {o : P → V} {U : P → Finset V} {q : V → ℕ} {b : ℝ} (B : Buckets o U q b)

theorem Buckets.mean (T : Finset (V × V)) :
    (∑ i, ∑ a, if (o i, a) ∈ T then B.draw.atom i a else 0) ≤ budget q b T := by
  have eq (i : P) : (∑ a, if (o i, a) ∈ T then B.draw.atom i a else 0) =
      ∑ e ∈ T, if o i = e.1 then B.draw.atom i e.2 else 0 := by
    rw [← sum_filter, ← sum_filter]
    refine sum_bij' (fun a _ => (o i, a)) (fun e _ => e.2) ?_ ?_ ?_ ?_ ?_
    · exact fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).2, rfl⟩
    · intro e he
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [(mem_filter.mp he).2]
      exact (mem_filter.mp he).1
    · exact fun _ _ => rfl
    · exact fun e he => Prod.ext (mem_filter.mp he).2 rfl
    · exact fun _ _ => rfl
  simp_rw [eq]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  by_cases hit : ∃ i, o i = e.1 ∧ e.2 ∈ U i
  · obtain ⟨i, own, mem⟩ := hit
    rw [sum_eq_single_of_mem i (mem_univ i), ite_eq_left own]
    · rw [← own]
      simpa only [Buckets.draw, ite_eq_left mem] using B.fee i
    · intro j _ ne
      by_cases hj : o j = e.1
      · have out : e.2 ∉ U j := disjoint_left.mp (B.sep i j (own.trans hj.symm) ne.symm) mem
        simp [Buckets.draw, out]
      · simp [hj]
  · have zero (i) : (if o i = e.1 then B.draw.atom i e.2 else 0) = 0 := by
      split
      next own =>
        have out : e.2 ∉ U i := fun mem => hit ⟨i, own, mem⟩
        simp [Buckets.draw, out]
      · rfl
    simp only [zero, sum_const_zero]
    exact div_nonneg (Nat.cast_nonneg _) B.pos.le

end
end TotalColoring.Restore
