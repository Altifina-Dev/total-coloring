import MultiTotal.LinkedEmpty

/-! The exact scope of the second assertion of Lemma 2.8.
The first assertion is Data.linked_sum with no extra hypothesis.
For all partitions together the weakest qualification allows a
zero bound at position zero, even when some later bound is negative. -/

namespace MultiTotal.Linked.Data

open Finset
open scoped Classical
noncomputable section

variable {Q α : Type} [Fintype Q] {j : ℕ} (D : Data Q j)

theorem pattern_iff (C : Pos j → α) :
    ((∑ x ∈ D.pattern C, D.weight x) ≤
      (∏ i ∈ firsts C ∩ D.roots, D.m i) * ∏ i ∈ firsts C \ D.roots, D.d i) ↔
    0 ≤ (∏ i ∈ firsts C ∩ D.roots, D.m i) * ∏ i ∈ firsts C \ D.roots, D.d i := by
  constructor
  · exact fun h => (sum_nonneg fun x _ => D.weight_nn x).trans h
  · intro h
    by_cases ne : Nonempty Q
    · exact D.linked_pattern C
    rw [sum_eq_zero (fun x _ => (ne ⟨x 0⟩).elim)]
    exact h

private theorem split_firsts (i : Pos j) (zero : i ≠ 0) :
    firsts (fun k : Pos j => if k = i then i else 0) = {0,i} := by
  let C := fun k : Pos j => if k = i then i else 0
  change firsts C = _
  ext k
  rw [mem_insert,mem_singleton]
  constructor
  · intro h
    by_cases hz : k = 0
    · exact .inl hz
    refine .inr (by_contra fun ne => ?_)
    exact (first_iff C).mp h 0 (lt_of_le_of_ne (Fin.zero_le k) (Ne.symm hz))
      (by simp only [C,ite_eq_right zero.symm,ite_eq_right ne])
  · rintro (rfl | rfl)
    · exact first_zero C
    · exact (first_iff C).mpr (fun l hl => by simp [C,hl.ne,zero.symm])

theorem all_patterns_iff :
    (∀ (L : Type) (C : Pos j → L), (∑ x ∈ D.pattern C, D.weight x) ≤
      (∏ i ∈ firsts C ∩ D.roots, D.m i) * ∏ i ∈ firsts C \ D.roots, D.d i) ↔
      D.m 0 = 0 ∨ ∀ i ∉ D.roots, 0 ≤ D.d i := by
  constructor
  · intro h
    by_cases hz : D.m 0 = 0
    · exact .inl hz
    right
    intro i hi
    have ne : i ≠ 0 := fun e => hi (e.symm ▸ D.start)
    let C := fun k : Pos j => if k = i then i else 0
    have ok := (D.pattern_iff C).mp (h _ C)
    have left : ({0,i} : Finset (Pos j)) ∩ D.roots = {0} := by
      ext k
      simp only [mem_inter,mem_insert,mem_singleton]
      exact ⟨fun h => h.1.resolve_right (fun e => hi (e ▸ h.2)),
        fun h => ⟨.inl h,h.symm ▸ D.start⟩⟩
    have right : ({0,i} : Finset (Pos j)) \ D.roots = {i} := by
      ext k
      simp only [mem_sdiff,mem_insert,mem_singleton]
      exact ⟨fun h => h.1.resolve_left (fun e => h.2 (e.symm ▸ D.start)),
        fun h => ⟨.inr h,h.symm ▸ hi⟩⟩
    rw [show firsts C = {0,i} from split_firsts i ne,left,right,
      prod_singleton,prod_singleton] at ok
    exact nonneg_of_mul_nonneg_right ok (lt_of_le_of_ne (D.m_nn D.start) (Ne.symm hz))
  · rintro (zero | nn) L C
    · apply (D.pattern_iff C).mpr
      rw [← mul_prod_erase _ _ (mem_inter.mpr ⟨first_zero C,D.start⟩),zero,zero_mul,zero_mul]
    · exact D.linked_pattern_of_nonneg C nn

end
end MultiTotal.Linked.Data
